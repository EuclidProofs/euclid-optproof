# Euclid OptProof v2

[![Euclid OptProof CI](https://github.com/EuclidProofs/euclid-optproof/actions/workflows/optproof-ci.yml/badge.svg)](https://github.com/EuclidProofs/euclid-optproof/actions/workflows/optproof-ci.yml)
[![Live Verification Terminal](https://img.shields.io/badge/Live_Terminal-euclidproofs.github.io-00e5ff?style=flat&logo=githubpages)](https://euclidproofs.github.io/euclid-optproof/)
[![Lean 4](https://img.shields.io/badge/Lean_4-nightly--2026--11--17-blue?style=flat)](lean_project/lean-toolchain)
[![lean-svm](https://img.shields.io/badge/lean--svm-b74f415-00e676?style=flat)](https://github.com/asymmetric-research/lean-svm)
[![Proofs](https://img.shields.io/badge/Verified-12%2F12_%C2%B7_0_sorrys-00e676?style=flat)](reports/optproof_summary.json)

**Proof-Carrying Solana sBPF Superoptimizer & Mechanical Lean 4 Refinement Verifier (Register + Account-Buffer Memory)**

Euclid OptProof optimizes compiled Solana sBPF bytecode (`.so` ELF64 binaries or `.s` assembly)—including both **pure-register hot paths** and **memory-mutating Pinocchio/Anchor Solana account-buffer handlers (`ldxdw`/`stxdw`/`stdw`)**—to cut Compute Unit (CU) consumption and bytecode size, and **mechanically proves** every optimization bit-for-bit sound across all $2^{64}$ possible machine states and arbitrary account buffers in **Lean 4** against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) (Firedancer-conformance sBPF semantics).

Every verified kernel ships with:
1. A drop-in optimized **ELF64 `.so` binary** (`artifacts/elf/<id>_opt.so`),
2. A standalone, zero-`sorry`, zero-custom-axiom **Lean 4 formal proof** (`lean_project/EuclidOptProof/Verified/<Kernel>.lean`) proving `Svm.Refines AtEntry refProg optProg` (register kernels) or `Svm.Refines (AccountBufAt n) refProg optProg` (Solana account-buffer memory kernels), and
3. A SHA-256-bound **JSON Proof Certificate** (`reports/certificates/<id>.json`) audited by Lean 4's kernel (`warningAsError = true`) and `#print axioms`.

---

## Verified Benchmark Results (12/12 Solana Hot-Path Kernels)

All **12 benchmarks** (**8 pure-register** + **4 memory-mutating 32-byte account-buffer** kernels) were optimized end-to-end, pre-fuzzed across **121,812** adversarial & random 64-bit register + memory inputs, and mechanically verified by Lean 4 (`leanprover/lean4-nightly:nightly-2026-11-17`, `lean-svm @ b74f415`) with **0 errors, 0 warnings, 0 `sorry`s, and 0 custom axioms** in **19.40 seconds total** (`lake build EuclidOptProof`: **0.21s** cached whole-library check, 262 Lake jobs):

| # | Kernel | Model | Category | Ref CU (max) | Opt CU (exact) | CU Saved | `.text` Bytes | Opt `.text` SHA-256 | Lean 4 Time | Status |
|---:|---|---|---|---:|---:|---:|---:|---|---:|:---:|
| 1 | `lp_share_halve` | Register (`AtEntry`) | AMM / Liquidity Math | 7 | 3 | **-4 (-57.14%)** | 56 → 24 B | `aee6ceb1aff3…` | 5.38s | VERIFIED |
| 2 | `account_align8` | Register (`AtEntry`) | Zero-Copy Serialization | 7 | 4 | **-3 (-42.86%)** | 56 → 32 B | `1dbe53880a15…` | 1.25s | VERIFIED |
| 3 | `amm_fee_div1024` | Register (`AtEntry`) | DEX Fee Accounting | 9 | 3 | **-6 (-66.67%)** | 88 → 24 B | `c6bc04ef4f59…` | 1.23s | VERIFIED |
| 4 | `account_align64_cache` | Register (`AtEntry`) | High-Frequency Orderbook | 9 | 4 | **-5 (-55.56%)** | 72 → 32 B | `baad5b5be3d0…` | 1.22s | VERIFIED |
| 5 | `bitfield_flag_extract` | Register (`AtEntry`) | Token / Account Parser | 7 | 4 | **-3 (-42.86%)** | 72 → 32 B | `ebd52cb602d0…` | 1.11s | VERIFIED |
| 6 | `oracle_price_q32_scale` | Register (`AtEntry`) | Perp / Oracle Math | 11 | 4 | **-7 (-63.64%)** | 88 → 32 B | `dd1a9b7cee8c…` | 1.11s | VERIFIED |
| 7 | `clmm_tick_floor_align` | Register (`AtEntry`) | CLMM / Tick Spacing | 10 | 3 | **-7 (-70.00%)** | 80 → 24 B | `8f238ea86f9b…` | 1.22s | VERIFIED |
| 8 | `vault_net_fee_deduct` | Register (`AtEntry`) | Vault / Settlement Math | 14 | 6 | **-8 (-57.14%)** | 112 → 48 B | `a40beab544dd…` | 1.21s | VERIFIED |
| 9 | `pinocchio_vault_deposit_fee` | **Memory (`AccountBufAt 32`)** | Memory / Vault Account | 18 | 12 | **-6 (-33.33%)** | 144 → 96 B | `7f3c93b3a51c…` | 1.44s | VERIFIED |
| 10 | `anchor_account_header_bump` | **Memory (`AccountBufAt 32`)** | Memory / Account Header | 16 | 11 | **-5 (-31.25%)** | 128 → 88 B | `c40a4712cd0b…` | 1.41s | VERIFIED |
| 11 | `clob_order_slot_update` | **Memory (`AccountBufAt 32`)** | Memory / CLOB Account | 16 | 10 | **-6 (-37.50%)** | 128 → 80 B | `f61a0669307b…` | 1.42s | VERIFIED |
| 12 | `spl_balance_split_transfer` | **Memory (`AccountBufAt 32`)** | Memory / Token Transfer | 19 | 12 | **-7 (-36.84%)** | 152 → 96 B | `b55cfeb0a871…` | 1.42s | VERIFIED |
| **ALL** | **Aggregate (12 Kernels)** | **8 Register + 4 Memory** | **Solana DeFi & Runtime Suite** | **143** | **76** | **-67 (-46.85% agg / -49.57% avg)** | **1,176 → 608 B (-48.30%)** | **24 ELF64 `.so` binaries** | **19.40s** | **12/12 VERIFIED** |

- **Instruction compression**: `147 → 76` instructions (**-71 instructions**, **-48.30%** `.text` byte reduction).
- **ELF64 `.so` savings**: `4,536 → 3,968` bytes (**-568 bytes**, **-12.52%** total binary reduction).
- **Adversarial soundness (register & memory)**:
  - Off-by-one arithmetic (`adversarial_buggy_pair()`) is **mechanically rejected** by Lean 4 when bypassing the fuzzer.
  - Silent account-buffer corruption (`adversarial_buggy_memory_pair()`, where `r0 == 0` matches on every input and CUs decrease, yet `[r1+0]` is incremented by `+1`) is **mechanically rejected** by both the memory fuzzer and Lean 4's kernel.

---

## Architecture & Trusted Computing Base (TCB)

Euclid OptProof separates **untrusted optimization** from **trusted mechanical verification**: even if the Python superoptimizer had a subtle register or aliasing bug, **no unsound binary can ever receive a valid certificate** because Lean 4's typechecker independently verifies the raw 64-bit sBPF bytecode words.

```mermaid
flowchart LR
    A["Input sBPF\n(ELF64 .so or .s ASM)"] --> B["Untrusted Multi-Pass\nsBPF Superoptimizer\n(ALU + RLE / SLF / DSE)"]
    B --> C["10k-Input Differential\nRegister + Memory Fuzz Gate"]
    C --> D["Lean 4 Proof Synthesizer\n(AtEntry / AccountBufAt)"]
    D --> E["Trusted Computing Base\nLean 4 Kernel + bv_decide\n+ asymmetric-research/lean-svm"]
    E -->|0 errors, 0 warnings,\n0 sorrys, clean axioms| F["Proof-Carrying Output\nopt.so + .lean + SHA-256 cert.json"]
    E -->|Counterexample / mem mismatch| G["REJECTED\n(No certificate emitted)"]
```

### Formal Refinement Guarantees (Register & Solana Account Memory)

For every verified kernel, Lean 4 proves one of:

```lean
-- Pure register hot paths (8 kernels):
theorem opt_refines : Svm.Refines AtEntry refProg optProg

-- Memory-mutating Solana input-account handlers (4 kernels):
theorem opt_refines : Svm.Refines (AccountBufAt 32) refProg optProg
```

Under `Svm.Proof.Refine` and `EuclidOptProof/Base.lean`:
- `AccountBufAt n m` models Firedancer's `fd_vm_init` entry state: `m.pc = 0`, `m.frames = []`, `m.getReg 1 = inputRegionStart` (`0x400000000`), and input region `0` is a writable flat account buffer starting at `vaddrOffset = 0` with at least `n` bytes of data and reserved address space.
- For **every** syscall handler, environment, and 64-bit initial machine state $s$ (with arbitrary initial register values and arbitrary initial account-buffer bytes) satisfying the precondition, whenever `refProg` exits in state $s_1$, `optProg` exits in state $s_2$ such that:
  1. **Bit-exact return register**: `s₂.toMachine.getReg 0 = s₁.toMachine.getReg 0`,
  2. **Byte-for-byte identical Solana VM memory**: `s₂.toMachine.mem = s₁.toMachine.mem` (proved via zero-`sorry` `loadLE64`/`storeLE64` read-after-write, disjointness, dead-store overwrite, and offset-sorted commutativity lemmas in `EuclidOptProof/Base.lean`), and
  3. **Provably non-increasing CU usage**: `s₁.cu ≤ s₂.cu`.

Every proof is compiled with `warningAsError = true` and audited via `#print axioms` permitting only Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) and Lean 4's scoped native `bv_decide` LRAT verifier checks—strictly forbidding `sorryAx` and all custom axioms.

---

## Drop-In GitHub Action (Continuous PR Proof CI)

Drop Euclid OptProof directly into any Solana / Anchor / Pinocchio repository to optimize compiled `.so` bytecode, mechanically verify bit-exact register & memory refinement in Lean 4 on every pull request, and post a sticky PR verification report (`<!-- euclid-optproof-report -->`):

### Verify a Compiled Solana `.so` Binary on Every PR (`mode: elf`)
```yaml
name: Solana OptProof PR Gate
on: [pull_request]
permissions:
  contents: read
  pull-requests: write

jobs:
  optproof:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: EuclidProofs/euclid-optproof@main
        with:
          mode: elf
          target: target/deploy/my_program.so
          out-dir: optproof-artifacts
          comment-pr: "true"
```

### Run the Full 12-Kernel Verification Suite (`mode: suite`)
```yaml
      - uses: EuclidProofs/euclid-optproof@main
        with:
          mode: suite
          out-dir: euclid-optproof-out
          comment-pr: "true"
```

Outputs exported by the action: `verified`, `cu-saved`, `cu-pct-saved`, `kernels-verified`, `kernels-total`, and `report-markdown`.

---

## CLI Usage

Run commands from the repository root:

### 1. Run Full 12-Kernel Verification Suite (8 Register + 4 Memory)
Optimizes all 12 Solana hot-path kernels, emits 24 ELF64 `.so` binaries (`artifacts/elf/<id>_{ref,opt}.so`), synthesizes and Lean-4-verifies all 12 modules, builds the entire `EuclidOptProof` Lean library, and writes `reports/certificates/*.json` + `reports/optproof_summary.json`:

```bash
python3 -m optproof.cli run-suite
```

### 2. Optimize & Formally Verify Any Custom sBPF Assembly (`.s`)
Automatically detects register vs. account-buffer memory kernels (or override buffer size with `--mem-size`):

```bash
python3 -m optproof.cli optimize-asm path/to/kernel.s --name my_kernel --out-dir artifacts/custom
```

### 3. Extract `.text`, Optimize & Verify a Real ELF64 `.so` Binary
Works seamlessly on both register and memory-mutating `.so` binaries:

```bash
python3 -m optproof.cli optimize-elf artifacts/elf/pinocchio_vault_deposit_fee_ref.so --out-dir /tmp/optproof_out
```

### 4. Re-Audit an Existing Lean 4 Kernel Proof
Re-runs `lake build` and `#print axioms` on an existing verified module:

```bash
python3 -m optproof.cli verify-proof lp_share_halve
python3 -m optproof.cli verify-proof spl_balance_split_transfer --json
```

### 5. Whole-Library Lean 4 Build, Audit Terminal & QA Suite
```bash
# Re-verify every theorem in the entire Lean 4 project at once (warningAsError = true)
(cd lean_project && ~/.elan/bin/lake build EuclidOptProof)

# Generate the dark-mode HTML Audit Terminal, GitHub Pages mirror, and benchmark PNG chart
python3 -m optproof.dashboard

# Run the full adversarial QA, memory-corruption rejection & soundness test suite
pytest -v tests/test_optproof.py
```

---

## Repository Layout

```text
euclid-optproof/
├── action.yml                # Reusable composite GitHub Action (`EuclidProofs/euclid-optproof@main`)
├── .github/workflows/
│   └── optproof-ci.yml       # Live Cloud Lean 4 CI (lake build, 12-kernel suite, pytest QA, artifacts)
├── optproof/
│   ├── sbpf.py               # Bit-exact sBPF v0 ALU/JMP/LOAD/STORE codec, ELF64 .so I/O, VM + memory sim
│   ├── optimizer.py          # Multi-pass sBPF superoptimizer (ALU + RLE/SLF/DSE memory passes) + fuzzer
│   ├── benchmarks.py         # 12 Solana kernels (8 register + 4 memory) + register & memory adversarial pairs
│   ├── proof_gen.py          # Automated Lean 4 symbolic-execution & memory/bv_decide proof synthesizer
│   ├── verifier.py           # Real Lean 4 `lake build` runner, `#print axioms` auditor, cert emitter
│   ├── cli.py                # CLI (`run-suite`, `optimize-asm`, `optimize-elf`, `verify-proof`)
│   ├── ci_report.py          # GitHub Actions PR comment & step summary Markdown generator
│   └── dashboard.py          # Interactive dark-mode Audit Terminal HTML & high-res chart generator
├── lean_project/
│   ├── lakefile.toml         # Lean 4 package (`warningAsError = true`, dep on `lean-svm`)
│   ├── EuclidOptProof.lean   # Umbrella library importing Base + all 12 Verified.* kernel modules
│   └── EuclidOptProof/
│       ├── Base.lean         # `AtEntry`, `AccountBufAt`, ByteArray/storeLE64/loadLE64 lemmas & tactics
│       └── Verified/*.lean   # 12 machine-checked zero-sorry Lean 4 refinement proofs
├── artifacts/elf/            # 24 ELF64 `.so` binaries (`<id>_ref.so` & `<id>_opt.so`)
├── reports/
│   ├── optproof_summary.json # Master v2 aggregate benchmark & verification metrics
│   ├── certificates/*.json   # 12 per-kernel SHA-256 proof certificates (repo-relative paths)
│   ├── optproof_report.html  # Interactive Audit Terminal
│   └── charts/               # High-DPI benchmark summary visuals
├── docs/                     # Synced GitHub Pages mirror (`index.html`, `.nojekyll`)
└── tests/
    └── test_optproof.py      # Adversarial formal-methods, memory-corruption, codec & CLI QA suite
```
