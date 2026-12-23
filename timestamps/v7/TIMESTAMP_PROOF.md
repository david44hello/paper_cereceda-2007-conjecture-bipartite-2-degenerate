# Cryptographic Timestamp Proof — paper_cereceda-2007-conjecture-bipartite-2-degenerate (v7)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_cereceda-2007-conjecture-bipartite-2-degenerate (v7)`
- **Proof Package Generated:** `2026-12-23 04:10:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cc63a5d22cef877763a0286308d0f09cf4c2127b591f31c60a4715ca9203a245`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:10:15 UTC** (signed by DigiCert, serial `0xB3BD370EACEA73DB6EB46E5B5FD4F069`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf` | 590,419 | `79cf623dde5eb4afff62b3cb53540746276f8a8ef62c60e60b10d35c369cfc61` |
| `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7.tex` | 82,432 | `7848623ba0e2db19f0ccc643c1746fbeba314830e17193c9c026c69bb414acf5` |
| `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_source.zip` | 39,757 | `9b545115907d63c920e81d3535903011570eea6908522df50a6c20a3e555d2d5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cc63a5d22cef877763a0286308d0f09cf4c2127b591f31c60a4715ca9203a245`) at **`2026-12-23 04:10:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf.tsr` certifies `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf` (SHA-256 `79cf623dde5eb4afff62b3cb53540746276f8a8ef62c60e60b10d35c369cfc61`) at **`2026-12-23 04:10:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cc63a5d22cef877763a0286308d0f09cf4c2127b591f31c60a4715ca9203a245`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf.ots` certifies `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf` (SHA-256 `79cf623dde5eb4afff62b3cb53540746276f8a8ef62c60e60b10d35c369cfc61`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551190
- **GitHub:** https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v7
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551190`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v7`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf` and `Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
