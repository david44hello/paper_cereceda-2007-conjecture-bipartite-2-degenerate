"""Check the theorem roster and placeholder bodies of the independent challenge."""
from pathlib import Path
import json
import re
import sys

# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

root = Path.cwd()
solution = (root / 'Cereceda/Paper/Statements.lean').read_text()
challenge = (root / 'Cereceda/Challenge/Statements.lean').read_text()
config = json.loads((root / 'comparator.json').read_text())
# Both statement files use top-level theorem headers. The bodies in the challenge
# consist of a single placeholder. Lake checks the elaborated types and dependencies.
def declarations(text):
    return re.findall(r'^(private )?theorem\s+(\w+)\b', text, re.M)

headlines = json.loads((root / 'comparator-headlines.json').read_text())
standard = {'propext', 'Quot.sound', 'Classical.choice'}
if len(config['permitted_axioms']) != 3 or set(config['permitted_axioms']) != standard:
    sys.exit('The comparator permits exactly the three standard axioms')
headline_names = ['Cereceda.thm_1_2', 'Cereceda.prop_1_3']
if config['definition_names'] or headlines != dict(config, theorem_names=headline_names):
    sys.exit('The headline configuration must change only the two target names')

expected = declarations(solution)
if declarations(challenge) != expected:
    sys.exit('Challenge and solution theorem declarations differ')
names = ['Cereceda.' + name for private, name in expected if not private]
if len(names) != len(set(names)) or config['theorem_names'] != names:
    sys.exit('Comparator target list differs from the public solution declarations')
private_names = {name for private, name in expected if private}
if private_names != {'thm_1_2_early', 'prop_1_3_lforms', 'prop_1_3_connected'}:
    sys.exit('Unexpected private challenge declarations')
# Match each body independently, so a misplaced placeholder cannot hide a filled proof.
blocks = re.split(r'^(?:private )?theorem\s+\w+\b', challenge, flags=re.M)[1:]
for (_, name), block in zip(expected, blocks):
    if not re.search(r':=\s*(?:by\s+)?sorry\b', block) or len(re.findall(r'\bsorry\b', block)) != 1:
        sys.exit(f'Challenge theorem {name} needs one placeholder body')
if len(re.findall(r'\bsorry\b', challenge)) != len(expected):
    sys.exit('Unexpected challenge placeholder outside a theorem')
print(f'Challenge: {len(names)} compared public statements and {len(private_names)} private helpers')
