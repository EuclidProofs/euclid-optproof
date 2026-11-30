# Euclid OptProof

**Proof-Carrying Solana sBPF Superoptimizer & Mechanical Lean 4 Refinement Verifier**

[![Live Verification Terminal](https://img.shields.io/badge/Live_Audit_Terminal-Euclid_OptProof-00e5ff?style=for-the-badge&logoColor=0b0f17)](https://euclidproofs.github.io/euclid-optproof/)
![Lean 4](https://img.shields.io/badge/Lean_4-nightly--2026--11--17-00e676?style=for-the-badge)
![Zero Sorry](https://img.shields.io/badge/Proofs-8%2F8_Verified_%C2%B7_0_sorrys-00e676?style=for-the-badge)

> **[Launch the Live Interactive Verification Terminal →](https://euclidproofs.github.io/euclid-optproof/)** — inspect side-by-side sBPF disassembly, SHA-256 ELF64 digests, full zero-`sorry` Lean 4 proofs & `#print axioms` audits, and the Solana Mainnet Priority-Fee ROI Calculator directly in your browser.

![Euclid OptProof Verified Solana sBPF Benchmarks](reports/charts/optproof_benchmarks.png)

Euclid OptProof optimizes compiled Solana sBPF bytecode (`.so` ELF64 binaries or `.s` assembly) to cut Compute Unit (CU) consumption and bytecode size—and **mechanically proves** every optimization bit-for-bit sound across all $2^{64}$ possible 64-bit machine states in **Lean 4** against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) (Firedancer-conformance sBPF semantics).

Every verified kernel ships with:
1. A drop-in optimized **ELF64 `.so` binary** (`artifacts/elf/<id>_opt.so`),
2. A standalone, zero-`sorry`, zero-custom-axiom **Lean 4 formal proof** (`lean_project/EuclidOptProof/Verified/<Kernel>.lean`) proving `Svm.Refines AtEntry refProg optProg`, and
3. A SHA-256-bound **JSON Proof Certificate** (`reports/certificates/<id>.json`) audited by Lean 4's kernel (`warningAsError = true`) and `#print axioms`.

---

## Verified Benchmark Results (8/8 Solana Hot-Path Kernels)

All 8 benchmarks below were optimized end-to-end, pre-fuzzed across **80,828** adversarial & random 64-bit inputs, and mechanically verified by Lean 4 (`leanprover/lean4-nightly:nightly-2026-11-17`, `lean-svm @ b74f415`) with **0 errors, 0 warnings, 0 `sorry`s, and 0 custom axioms** in **8.69 seconds total** (`lake build EuclidOptProof`: **0.15s** cached whole-library check):

| Kernel | Category | Ref CU (max) | Opt CU (exact) | CU Saved | `.text` Bytes | Opt `.text` SHA-256 | Lean 4 Time | Status |
|---|---|---:|---:|---:|---:|---|---:|:---:|
| `lp_share_halve` | AMM / Liquidity Math | 7 | 3 | **-4 (-57.14%)** | 56 → 24 B | `aee6ceb1aff3…` | 3.29s | VERIFIED |
| `account_align8` | Zero-Copy Serialization | 7 | 4 | **-3 (-42.86%)** | 56 → 32 B | `1dbe53880a15…` | 0.63s | VERIFIED |
| `amm_fee_div1024` | DEX Fee Accounting | 9 | 3 | **-6 (-66.67%)** | 88 → 24 B | `c6bc04ef4f59…` | 0.63s | VERIFIED |
| `account_align64_cache` | High-Frequency Orderbook | 9 | 4 | **-5 (-55.56%)** | 72 → 32 B | `baad5b5be3d0…` | 0.63s | VERIFIED |
| `bitfield_flag_extract` | Token / Account Parser | 7 | 4 | **-3 (-42.86%)** | 72 → 32 B | `ebd52cb602d0…` | 0.63s | VERIFIED |
| `oracle_price_q32_scale` | Perp / Oracle Math | 11 | 4 | **-7 (-63.64%)** | 88 → 32 B | `dd1a9b7cee8c…` | 0.62s | VERIFIED |
| `clmm_tick_floor_align` | CLMM / Tick Spacing | 10 | 3 | **-7 (-70.00%)** | 80 → 24 B | `8f238ea86f9b…` | 1.13s | VERIFIED |
| `vault_net_fee_deduct` | Vault / Settlement Math (`r1, r2`) | 14 | 6 | **-8 (-57.14%)** | 112 → 48 B | `a40beab544dd…` | 1.14s | VERIFIED |
| **Aggregate (8 Kernels)** | **Solana DeFi & Runtime Suite** | **74** | **31** | **-43 (-58.11% agg / -56.98% avg)** | **624 → 248 B (-60.26%)** | **16 ELF64 `.so` binaries** | **8.69s** | **8/8 VERIFIED** |

- **Instruction compression**: `78 → 31` instructions (**-47 instructions**, **-60.26%** `.text` byte reduction).
- **ELF64 `.so` savings**: `2,864 → 2,488` bytes (**-376 bytes**, **-13.13%** total binary reduction).
- **Adversarial soundness**: Feeding an intentionally off-by-one buggy candidate (`adversarial_buggy_pair()`) directly to Lean 4 (bypassing the fuzzer) is **mechanically rejected** by `bv_decide` with a concrete 64-bit counterexample.

---

## Architecture & Trusted Computing Base (TCB)

Euclid OptProof separates **untrusted optimization** from **trusted mechanical verification**: even if the Python superoptimizer had a subtle bug, **no unsound binary can ever receive a valid certificate** because Lean 4's typechecker independently verifies the raw 64-bit bytecode words.

```mermaid
flowchart LR
    A["Input sBPF\n(ELF64 .so or .s ASM)"] --> B["Untrusted Multi-Pass\nsBPF Superoptimizer\n(optproof/optimizer.py)"]
    B --> C["10k-Input Differential\n64-Bit Fuzz Gate"]
    C --> D["Lean 4 Proof Synthesizer\n(optproof/proof_gen.py)"]
    D --> E["Trusted Computing Base\nLean 4 Kernel + bv_decide\n+ asymmetric-research/lean-svm"]
    E -->|0 errors, 0 warnings,\n0 sorrys, clean axioms| F["Proof-Carrying Output\nopt.so + .lean + SHA-256 cert.json"]
    E -->|Counterexample found| G["REJECTED\n(No certificate emitted)"]
```

### Formal Refinement Guarantee

For every verified kernel, Lean 4 proves:

```lean
theorem opt_refines : Svm.Refines AtEntry refProg optProg
```

Under `Svm.Proof.Refine`, for **every** syscall handler, environment, and 64-bit initial machine state $s$ satisfying `AtEntry` (`pc = 0 ∧ frames = []`):
- Whenever `refProg` exits with final state $s_1$,
- `optProg` exits with final state $s_2$ such that:
  1. **Bit-exact return register**: `s₂.toMachine.getReg 0 = s₁.toMachine.getReg 0`,
  2. **Identical Solana VM memory**: `s₂.toMachine.mem = s₁.toMachine.mem`, and
  3. **Provably non-increasing CU usage**: `s₁.cu ≤ s₂.cu` (at least as many Compute Units remaining).

Every proof is compiled with `warningAsError = true` and audited via `#print axioms` permitting only Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) and Lean 4's scoped native `bv_decide` LRAT verifier checks—strictly forbidding `sorryAx` and all custom axioms.

---

## CLI Usage

Run commands from the project root (`euclid-optproof/`):

### 1. Run Full 8-Kernel Verification Suite
Optimizes all 8 Solana hot-path kernels, emits `artifacts/elf/<id>_{ref,opt}.so`, synthesizes and verifies all 8 Lean 4 modules, builds the entire `EuclidOptProof` Lean library, and writes `reports/certificates/*.json` + `reports/optproof_summary.json`:

```bash
python3 -m optproof.cli run-suite
```

### 2. Optimize & Formally Verify Any Custom sBPF Assembly (`.s`)
```bash
python3 -m optproof.cli optimize-asm path/to/kernel.s --name my_kernel --out-dir artifacts/custom
```

### 3. Extract `.text`, Optimize & Verify a Real ELF64 `.so` Binary
```bash
python3 -m optproof.cli optimize-elf artifacts/elf/account_align8_ref.so --name account_align8 --out-dir /tmp/optproof_out
```

### 4. Re-Audit an Existing Lean 4 Kernel Proof
Re-runs `lake build` and `#print axioms` on an existing verified module:

```bash
python3 -m optproof.cli verify-proof lp_share_halve
python3 -m optproof.cli verify-proof vault_net_fee_deduct --json
```

### 5. Whole-Library Lean 4 Build & Interactive Audit Terminal
```bash
# Re-verify every theorem in the entire Lean 4 project at once (warningAsError = true)
(cd lean_project && ~/.elan/bin/lake build EuclidOptProof)

# Generate the dark-mode HTML Audit Terminal & benchmark PNG chart
python3 -m optproof.dashboard

# Run the full adversarial QA & soundness test suite
pytest -v tests/test_optproof.py
```

---

## Repository Layout

```text
euclid-optproof/
├── optproof/
│   ├── sbpf.py               # Bit-exact sBPF v0 codec, ELF64 .so I/O, VM interpreter, DAG CU bounds
│   ├── optimizer.py          # Multi-pass sBPF superoptimizer + 10k-input differential fuzzer
│   ├── benchmarks.py         # 8 Solana DeFi/runtime hot-path kernels + adversarial buggy pair
│   ├── proof_gen.py          # Automated Lean 4 symbolic-execution & bv_decide proof synthesizer
│   ├── verifier.py           # Real Lean 4 `lake build` runner, `#print axioms` auditor, cert emitter
│   ├── cli.py                # CLI (`run-suite`, `optimize-asm`, `optimize-elf`, `verify-proof`)
│   └── dashboard.py          # Interactive dark-mode Audit Terminal HTML & high-res chart generator
├── lean_project/
│   ├── lakefile.toml         # Lean 4 package (`warningAsError = true`, dep on `lean-svm`)
│   ├── EuclidOptProof.lean   # Umbrella library importing Base + all 8 Verified.* kernel modules
│   └── EuclidOptProof/
│       ├── Base.lean         # Shared `mkProgram`, `AtEntry`, `sbpf_eq`, `sbpf_mem` tactics
│       └── Verified/*.lean   # 8 machine-checked zero-sorry Lean 4 refinement proofs
├── artifacts/elf/            # 16 ELF64 `.so` binaries (`<id>_ref.so` & `<id>_opt.so`)
├── reports/
│   ├── optproof_summary.json # Master aggregate benchmark & verification metrics
│   ├── certificates/*.json   # Per-kernel SHA-256 proof certificates
│   ├── optproof_report.html  # Interactive Audit Terminal
│   └── charts/               # High-DPI benchmark summary visuals
└── tests/
    └── test_optproof.py      # Adversarial formal-methods, codec, CLI & soundness QA suite
```
