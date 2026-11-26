#!/usr/bin/env python3
"""audit.py — status of every claim in Cereceda/Paper/Statements.lean, read from Lean's `#print axioms`.
Author: Dave Goel. Copyright (C) Dave Goel 2026--now.
Usage: audit.py <core> --oleans scratch|lake
  scratch: scripts/lc.sh oleans first (compile Statements.lean and its imports with lc.sh before); lake: after lake build."""
import csv
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRATCH_OLEAN_ENV = 'LEAN_SCRATCH_OLEAN'
STD = {'propext', 'Classical.choice', 'Quot.sound'}
LITERATURE = {
    'Cereceda.Cited.Cer07Thm522': 'Cereceda, Theorem 5.22',
    'Cereceda.Cited.BH22Thm1Quadratic': 'Bousquet–Heinrich, Theorem 1 (quadratic clause)',
    'Cereceda.Cited.BJLPP14Thm8': 'Bonamy et al., Theorem 8',
    'Cereceda.Cited.BJLPP14Thm10': 'Bonamy et al., Theorem 10',
}
STATEMENTS = 'Cereceda/Paper/Statements.lean'


def claim_names():
    src = (ROOT / 'Cereceda/Paper/Statements.lean').read_text()
    return re.findall(r'^theorem (\S+)', src, re.M)


def docstring_of(src, start):
    """The docstring directly above the declaration at `start` (only `open Classical in` may sit between), else ''."""
    end = src.rfind('-/', 0, start)
    begin = src.rfind('/--', 0, end)
    between = src[end + 2:start].strip()
    return src[begin:end] if begin != -1 and between in ('', 'open Classical in') else ''


GIVEN = re.compile(r'GIVEN NOT-FORMALIZED INPUT: (.*?)\.\s*$')


def given_inputs():
    """Claim -> the not-formalized inputs named in its docstring (rows proved from hypotheses that stand for facts)."""
    src = (ROOT / STATEMENTS).read_text()
    given = {}
    for m in re.finditer(r'^theorem (\S+)', src, re.M):
        g = GIVEN.search(' '.join(docstring_of(src, m.start()).split()))
        if g:
            given[m.group(1)] = g.group(1).strip()
    return given


def edition_map(names):
    """Read one current-edition source range for each public statement."""
    with (ROOT / 'CLAIM_MAP.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    if [row['declaration'] for row in rows] != names:
        raise SystemExit('CLAIM_MAP.tsv must list every public statement once in source order')
    editions = {row['edition'] for row in rows}
    if len(editions) != 1:
        raise SystemExit('CLAIM_MAP.tsv must name one frozen edition')
    paper = {}
    for row in rows:
        spans = row['short_tex_lines']
        if spans and not re.fullmatch(r'\d+(?:-\d+)?(?:, \d+(?:-\d+)?)*', spans):
            raise SystemExit(f"Invalid source range for {row['declaration']}: {spans}")
        paper[row['declaration']] = 'l. ' + spans if spans else None
    return editions.pop(), paper


def search_path(mode):
    lean_path = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, capture_output=True,
                               text=True, check=True).stdout.strip()
    if mode == 'scratch':
        if not os.environ.get(SCRATCH_OLEAN_ENV):
            raise SystemExit(f'scratch mode needs {SCRATCH_OLEAN_ENV} (the scratch olean dir)')
        return f'{os.environ[SCRATCH_OLEAN_ENV]}:{lean_path}'
    return lean_path


PREMISE_PROBE = '''
open Lean Elab Command
private def citedBinders : Expr → List Name
  | .forallE _ domain body _ =>
    let rest := citedBinders body
    match domain.getAppFn with
    | .const name _ => if (`Cereceda.Cited).isPrefixOf name then name :: rest else rest
    | _ => rest
  | _ => []

private def recordInputs (name : Name) : CommandElabM Unit := do
  let some ci := (← getEnv).find? name | throwError "unknown theorem {name}"
  let inputs := (citedBinders ci.type).map Name.toString
  logInfo m!"LITERATURE|{name}|{String.intercalate "," inputs}|END"
'''


def run_probe(core, names, mode):
    probe = ROOT / 'scripts' / 'AuditProbe.lean'
    commands = ''.join(f'#print axioms Cereceda.{nm}\nrun_cmd recordInputs `Cereceda.{nm}\n' for nm in names)
    probe.write_text('import Cereceda.Paper.Statements\n' + PREMISE_PROBE + commands)
    env = {'LEAN_PATH': search_path(mode), 'LEAN_NUM_THREADS': '1', 'PATH': '/usr/bin:/bin:' + str(Path.home() / '.elan/bin')}
    out = subprocess.run(['nice', '-n', '19', 'taskset', '-c', str(core), 'lean', str(probe)], cwd=ROOT,
                         capture_output=True, text=True, env=env)
    probe.unlink()
    if out.returncode != 0:
        raise SystemExit('probe failed:\n' + out.stdout + out.stderr)
    return out.stdout


def classify(text, names):
    status = {}
    for nm in names:
        m = re.search(rf"'Cereceda\.{re.escape(nm)}' depends on axioms: \[(.*?)\]", text, re.S)
        if m:
            axs = {a.strip() for a in m.group(1).replace('\n', ' ').split(',') if a.strip()}
        elif re.search(rf"'Cereceda\.{re.escape(nm)}' does not depend on any axioms", text):
            axs = set()
        else:
            raise SystemExit(f'no axiom line for {nm}')
        if 'sorryAx' in axs:
            status[nm] = ('OPEN', axs)
        elif axs <= STD:
            status[nm] = ('PROVED', axs)
        else:
            status[nm] = ('VIOLATION', axs)
    return status


KINDS = ('PROVED', 'PROVED-FROM-CITED', 'PROVED-GIVEN-INPUT', 'OPEN', 'VIOLATION')


def count_line(label, rows):
    counts = {k: sum(1 for v in rows.values() if v[0] == k) for k in KINDS}
    return f'{label}: ' + ' / '.join(f'{k} {counts[k]}' for k in KINDS) + f' (of {len(rows)})'


def mark_given(status, text):
    """Combine the named literature binders in the elaborated types with the paper's planar premises."""
    planar = given_inputs()
    records = re.findall(r'LITERATURE\|Cereceda\.(\w+)\|([^|\n]*)\|END', text)
    if [nm for nm, _ in records] != list(status):
        raise SystemExit('missing, duplicated or out-of-order literature premise record')
    for nm, raw in records:
        labels = [LITERATURE[key] for key in raw.split(',') if key]
        if nm in planar:
            labels.append(planar[nm])
        st, axioms = status[nm]
        if labels and st == 'PROVED':
            status[nm] = ('PROVED-GIVEN-INPUT', axioms | {'GIVEN: ' + '; '.join(labels)})
    return status


def write_report(status):
    version, paper = edition_map(list(status))
    claims = {nm: v for nm, v in status.items() if paper[nm]}
    lean_only = {nm: v for nm, v in status.items() if not paper[nm]}
    lines = ['# AUDIT — Cereceda, generated by scripts/audit.py from `#print axioms`', '',
             count_line(f'PAPER {version} CLAIMS', claims), '', count_line('LEAN-ONLY ROWS (no paper line)', lean_only), '',
             f'| # | Claim | Paper {version} | Status | Axioms |', '|---|---|---|---|---|']
    for idx, (nm, (st, axs)) in enumerate(status.items(), 1):
        lines.append(f'| {idx} | `{nm}` | {paper[nm] or "Lean-only"} | {st} | {", ".join(sorted(axs))} |')
    (ROOT / 'AUDIT.md').write_text('\n'.join(lines) + '\n')
    print(lines[2]); print(lines[4])


def main():
    if len(sys.argv) != 4 or sys.argv[2] != '--oleans' or sys.argv[3] not in ('scratch', 'lake'):
        raise SystemExit('usage: audit.py <core> --oleans scratch|lake')
    names = claim_names()
    transcript = run_probe(int(sys.argv[1]), names, sys.argv[3])
    write_report(mark_given(classify(transcript, names), transcript))


if __name__ == '__main__':
    main()
