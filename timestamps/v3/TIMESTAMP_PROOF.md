# Cryptographic Timestamp Proof — paper_riemannian-varifold-regularity (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_riemannian-varifold-regularity (v3)`
- **Proof Package Generated:** `2026-12-23 03:24:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `47963718d47d81bdb63fe135734934de9d33844ce0d9c8ea3253ce7313c2df8d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:24:21 UTC** (signed by DigiCert, serial `0xF1AF605969B3211375AD520E57BB40E5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_riemannian_varifold_regularity_v3_frozen.pdf` | 1,018,026 | `2be0cc8ddb777e92cb1fe789e9735bbec02590aba41c16e24fd0f1014e920b78` |
| `goel_riemannian_varifold_regularity_v3.tex` | 179,202 | `9c9a20af45ec330e7037974321c2884053a681f6d7c7de032b4709f400cdcf5e` |
| `goel_riemannian_varifold_regularity_v3_source.zip` | 187,495 | `3d98119c2249023eb832cec717587c654318ec087e8051c85ab79dfef6288790` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `47963718d47d81bdb63fe135734934de9d33844ce0d9c8ea3253ce7313c2df8d`) at **`2026-12-23 03:24:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_riemannian_varifold_regularity_v3_frozen.pdf.tsr` certifies `goel_riemannian_varifold_regularity_v3_frozen.pdf` (SHA-256 `2be0cc8ddb777e92cb1fe789e9735bbec02590aba41c16e24fd0f1014e920b78`) at **`2026-12-23 03:24:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `47963718d47d81bdb63fe135734934de9d33844ce0d9c8ea3253ce7313c2df8d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_riemannian_varifold_regularity_v3_frozen.pdf.ots` certifies `goel_riemannian_varifold_regularity_v3_frozen.pdf` (SHA-256 `2be0cc8ddb777e92cb1fe789e9735bbec02590aba41c16e24fd0f1014e920b78`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550603
- **GitHub:** https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550603`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_riemannian-varifold-regularity`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_riemannian_varifold_regularity_v3_frozen.pdf` and `goel_riemannian_varifold_regularity_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
