# EUCLID Registry

Records of deployed program binaries and the properties that have been proved about them.
The page built from this folder is `docs/registry/index.html`
(served at https://euclidproofs.github.io/euclid-optproof/registry/).

## What a record is

One JSON file per binary: `programs/<program_id>/<binary_sha256>.json`.

| Field | Meaning |
| --- | --- |
| `program` | Address, display name, cluster |
| `binary` | SHA-256, size, sBPF version, where the bytes came from |
| `scan` | Provable in-place rewrites found by `optproof.realpatch` |
| `properties` | Named statements about this exact binary |

Each property has a plain-language `statement` and a `status`:

- `proved`: machine-checked in Lean in this repository. The record names the Lean file, the module,
  the theorem count, the axioms relied on and the binary hashes the file must mention.
- `open`: stated, not proved. Stays on the record with a `blocked_on` reason.
- `external`: proved by a third party and linked by `url`. Not re-checked here.

A property is about bytes. When a program is upgraded its hash changes, it gets a new record, and
nothing carries over until it is proved again.

## Commands

```bash
python3 -m optproof.cli registry add program.so --program-id <ADDRESS> --name "Name"
python3 scan/dump_programs.py && python3 -m optproof.cli registry add-dir scan/bin   # top mainnet programs
python3 -m optproof.cli registry verify    # structure + Lean source checks
python3 -m optproof.cli registry build     # writes index.json and docs/registry/index.html
```

`verify` checks that every `proved` property points at a Lean file with the stated number of
theorems, no `sorry`, no declared axioms, and the binary hashes it claims to bind. It does not run
Lean; `cd lean_project && lake build <module>` does, and CI runs it.

## Not built yet

- Property templates in Lean for common program types (authority, conservation of funds).
- Plain-English to Lean statement drafting.
- A watcher that opens a new record when a program is upgraded.
