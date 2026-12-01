# Euclid OptProof

[![Euclid OptProof CI](https://github.com/EuclidProofs/euclid-optproof/actions/workflows/optproof-ci.yml/badge.svg)](https://github.com/EuclidProofs/euclid-optproof/actions/workflows/optproof-ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-nightly--2026--11--17-blue?style=flat)](lean_project/lean-toolchain)
[![lean-svm](https://img.shields.io/badge/lean--svm-b74f415-00e676?style=flat)](https://github.com/asymmetric-research/lean-svm)

**Proof-carrying compute-unit patches for deployed Solana sBPF programs, checked in Lean 4 against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) and differentially tested in Agave's runtime.**

## Headline result: mainnet `spl_p_token-1.0.0.so`, patched in place

`python3 -m optproof.cli realpatch spl_p_token-1.0.0.so --lean-module PToken` rewrites
**165 instruction words at 160 sites** of the production p-token binary
(`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, SHA-256 `8190d3f7…f98f697`). Every rewrite is
**layout-preserving**: no instruction is inserted, removed or moved, so jump offsets, call targets,
`.rodata` and function pointers stay valid without relocation, and the file size is unchanged.

| Rewrite | Sites | Before → after | Saves |
|---|---:|---|---:|
| `ja_exit` | 107 | `ja L` where `L: exit` → `exit` | 1 CU / execution |
| `jump_thread` | 48 | jump to `L` where `L: ja M` → jump straight to `M` | 1 CU / execution |
| `zext_mov32` | 5 | `mov64 rX, rY; lsh64 rX, 32; rsh64 rX, 32` → `mov32 rX, rY; ja +1` | 1 CU / execution |

**Measured in Agave's runtime** (`harness/mollusk-diff`, Mollusk 0.17.1 / Agave 4.4.2): 100,000 randomized
SPL-Token instructions across 17 instruction types, success and error paths. **0 mismatches**: the
program result, return data and every resulting account are byte-for-byte identical, and the patched binary
never uses more CUs. Total CU drops by **0.68%**
([`reports/realpatch/differential_100k.json`](reports/realpatch/differential_100k.json)).

| Instruction | Success path: CU before → after | Error paths: median CU saved |
|---|---:|---:|
| `Transfer` | 78 → 78 (−0) | −0 |
| `TransferChecked` | 105 → 105 (−0) | −0 |
| `MintTo` | 120 → 119 (−1) | −0 |
| `MintToChecked` | 153 → 151 (−2) | −1 |
| `Burn` | 131 → 130 (−1) | −0 |
| `BurnChecked` | 140 → 139 (−1) | −1 |
| `Approve` | 123 → 121 (−2) | −1 |
| `ApproveChecked` | 160 → 158 (−2) | −2 |
| `Revoke` | 101 → 99 (−2) | −2 |
| `SetAuthority` | 125 → 123 (−2) | −2 |
| `FreezeAccount` | 137 → 135 (−2) | −2 |
| `ThawAccount` | 134 → 132 (−2) | −2 |
| `CloseAccount` | 118 → 117 (−1) | −0 |
| `InitializeMint2` | 202 → 202 (−0) | — |
| `InitializeAccount3` | 233 → 232 (−1) | — |
| `GetAccountDataSize` | 179 → 177 (−2) | — |
| `AmountToUiAmount` | 394 → 392 (−2) | — |

These are honest, small numbers: p-token is already hand-tuned, and its hottest path (`Transfer` success)
does not hit any rewrite. The point is that the savings are **real, on a deployed binary, and
machine-checked**, rather than large savings on code written to be optimized.

### EUCLID Registry

[`registry/`](registry/README.md) holds one record per deployed binary, listing the properties that are
proved, open or externally proved for those exact bytes. The page built from it is at
[euclidproofs.github.io/euclid-optproof/registry](https://euclidproofs.github.io/euclid-optproof/registry/):
paste a program address to see its record and compare the bytes on record with mainnet.

### What is proved, and what is assumed

For every site, `lean_project/EuclidOptProof/RealPatch/PToken.lean` contains a theorem, instantiating a
generic lemma in [`RealPatch/Basic.lean`](lean_project/EuclidOptProof/RealPatch/Basic.lean), that holds for
**any** program carrying the site's literal instruction words at the site's pcs:

* `zext_mov32`, `ja_thread`, `jmp_thread`: from **every** machine state at the site's pc (arbitrary
  registers, memory and call frames), the patched program reaches the **identical** `Svm.Machine`
  (all 16 registers, pc, frames, memory) in strictly fewer instructions (`Svm.Machine.Steps`).
* `ja_exit`: the outcome of the final `exit` agrees on the full register file, memory and remaining
  frames; only the pc of a top-level return differs, which no caller can observe (`Svm.ObsEq`).

All 160 certificates and the generic lemmas build under `warningAsError = true` and depend only on Lean's
core axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `bv_decide` native-code axioms
([`reports/realpatch/lean_audit.json`](reports/realpatch/lean_audit.json)). Swapping a register or
mis-targeting a jump in any certificate makes it fail to check.

`realpatch` checks that the reference and patched ELFs carry exactly those words (`bind_check`), and that
the middle word of each `zext_mov32` window is not an entry point (over-approximated from every jump,
call, ELF entry and text-looking address in data). Composing the local theorems into "the patched program
behaves like the original with some instructions skipped" uses `Svm.Machine.Steps.run` plus one
assumption we state rather than hide: **syscall handlers depend on the compute meter only by charging
it.** That is true of Solana's syscalls, but `Svm.Refines` quantifies over arbitrary handlers, and for an
arbitrary handler *no* CU-saving change to a program with syscalls can be proved a refinement. A
machine-checked whole-program composition under a monotone-handler hypothesis is the next milestone.

`zext_mov32` relies on `mov32` with a register source zero-extending, which holds for sBPF v0/v1 and is
disabled for v2 (`lean-svm`: `Svm/Spec/Sbpf/Alu.lean`, SIMD-0174).

---

## Synthetic regression suite (14 hand-written kernels)

> **Read this table for what it is.** The reference kernels below were *written by hand* for the
> optimizer to improve: several contain no-op instructions (`add64 r4, 0`, `or64 r5, 0`), dead stores or
> redundant branches that `rustc`/LLVM does not emit. Kernel #1 is the `Halve` example that ships with
> `lean-svm` itself. The CU percentages measure the peephole rules on these inputs, **not** savings on real
> programs: the same rules run over all 2,992 straight-line blocks of p-token remove 2 instructions. The
> suite is kept as a regression test of the proof synthesizer. The "memory" kernels model a 32-byte account
> at offset 0 of the input region, which is a simplification of Solana's real input layout (account count
> and headers come first), and each proof covers the kernel as a whole program, not as a slice of a larger one.

All **14 benchmarks** (**8 pure-register** + **6 memory-mutating 32-byte account-buffer** kernels, including `rustc`/LLVM zero-extension & `spl_p_token-1.0.0.so`-modeled debit/credit transfer) were optimized end-to-end, pre-fuzzed across **142,304** adversarial & random 64-bit register + memory inputs, and mechanically verified by Lean 4 (`leanprover/lean4-nightly:nightly-2026-11-17`, `lean-svm @ b74f415`) with **0 errors, 0 warnings and 0 `sorry`s**; 13 of 14 proofs also depend on `bv_decide`'s native-evaluation axioms (`*._native.bv_decide.*`, listed in each certificate), i.e. they trust Lean's compiler in addition to its kernel, in **12.64 seconds total** (`lake build EuclidOptProof`: **0.20s** cached whole-library check):

| # | Kernel | Model | Category | Ref CU (max) | Opt CU (exact) | CU Saved | `.text` Bytes | Opt `.text` SHA-256 | Lean 4 Time | Status |
|---:|---|---|---|---:|---:|---:|---:|---|---:|:---:|
| 1 | `lp_share_halve` | Register (`AtEntry`) | AMM / Liquidity Math | 7 | 3 | **-4 (-57.14%)** | 56 → 24 B | `aee6ceb1aff3…` | 2.78s | VERIFIED |
| 2 | `account_align8` | Register (`AtEntry`) | Zero-Copy Serialization | 7 | 4 | **-3 (-42.86%)** | 56 → 32 B | `1dbe53880a15…` | 0.71s | VERIFIED |
| 3 | `amm_fee_div1024` | Register (`AtEntry`) | DEX Fee Accounting | 9 | 3 | **-6 (-66.67%)** | 88 → 24 B | `c6bc04ef4f59…` | 0.71s | VERIFIED |
| 4 | `account_align64_cache` | Register (`AtEntry`) | High-Frequency Orderbook | 9 | 4 | **-5 (-55.56%)** | 72 → 32 B | `baad5b5be3d0…` | 0.72s | VERIFIED |
| 5 | `bitfield_flag_extract` | Register (`AtEntry`) | Token / Account Parser | 7 | 4 | **-3 (-42.86%)** | 72 → 32 B | `ebd52cb602d0…` | 0.71s | VERIFIED |
| 6 | `oracle_price_q32_scale` | Register (`AtEntry`) | Perp / Oracle Math | 11 | 4 | **-7 (-63.64%)** | 88 → 32 B | `dd1a9b7cee8c…` | 0.71s | VERIFIED |
| 7 | `clmm_tick_floor_align` | Register (`AtEntry`) | CLMM / Tick Spacing | 10 | 3 | **-7 (-70.00%)** | 80 → 24 B | `8f238ea86f9b…` | 0.71s | VERIFIED |
| 8 | `vault_net_fee_deduct` | Register (`AtEntry`) | Vault / Settlement Math | 14 | 6 | **-8 (-57.14%)** | 112 → 48 B | `a40beab544dd…` | 0.71s | VERIFIED |
| 9 | `pinocchio_vault_deposit_fee` | **Memory (`AccountBufAt 32`)** | Memory / Vault Account | 18 | 12 | **-6 (-33.33%)** | 144 → 96 B | `7f3c93b3a51c…` | 0.70s | VERIFIED |
| 10 | `anchor_account_header_bump` | **Memory (`AccountBufAt 32`)** | Memory / Account Header | 16 | 11 | **-5 (-31.25%)** | 128 → 88 B | `c40a4712cd0b…` | 0.73s | VERIFIED |
| 11 | `clob_order_slot_update` | **Memory (`AccountBufAt 32`)** | Memory / CLOB Account | 16 | 10 | **-6 (-37.50%)** | 128 → 80 B | `f61a0669307b…` | 0.71s | VERIFIED |
| 12 | `spl_balance_split_transfer` | **Memory (`AccountBufAt 32`)** | Memory / Token Transfer | 19 | 12 | **-7 (-36.84%)** | 152 → 96 B | `b55cfeb0a871…` | 0.71s | VERIFIED |
| 13 | `rustc_u32_zext_flag_pack` | **Memory (`AccountBufAt 32`)** | Rust / LLVM Zero-Ext | 19 | 12 | **-7 (-36.84%)** | 152 → 96 B | `5bd5864c7ba2…` | 0.71s | VERIFIED |
| 14 | `ptoken_transfer_debit_credit` | **Memory (`AccountBufAt 32`)** | SPL P-Token Transfer | 15 | 9 | **-6 (-40.00%)** | 120 → 72 B | `77ea524fa024…` | 1.31s | VERIFIED |
| **ALL** | **Aggregate (14 Kernels)** | **8 Register + 6 Memory** | **Solana DeFi & Runtime Suite** | **177** | **97** | **-80 (-45.20% agg / -47.97% avg)** | **1,448 → 776 B (-46.41%)** | **28 ELF64 `.so` binaries** | **12.64s** | **14/14 VERIFIED** |

- **Instruction compression**: `181 → 97` instructions (**-84 instructions**, **-46.41%** `.text` byte reduction).
- **ELF64 `.so` savings**: `5,368 → 4,696` bytes (**-672 bytes**, **-12.52%** total binary reduction).
- **Adversarial soundness (register & memory)**:
  - Off-by-one arithmetic (`adversarial_buggy_pair()`) is **mechanically rejected** by Lean 4 when bypassing the fuzzer.
  - Silent account-buffer corruption (`adversarial_buggy_memory_pair()`, where `r0 == 0` matches on every input and CUs decrease, yet `[r1+0]` is incremented by `+1`) is **mechanically rejected** by both the memory fuzzer and Lean 4's kernel.

---

## Real Production Binary Audit (`spl_p_token-1.0.0.so`)

Euclid OptProof v3 ingests and decodes **100%** of `anza-xyz/agave`'s compiled production **`spl_p_token-1.0.0.so`** (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, `108,600` bytes) directly from `lean_project/.lake/packages/svm/examples/p-token/spl_p_token-1.0.0.so` with **`0` decode errors** (`reports/ptoken_elf_audit.json`):

- **SHA-256**: `8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697`
- **sBPF Version / Entry**: `v0` (`e_flags=0x0`, `e_entry=0x828`, `entry_pc=225`)
- **`.text` Full Decode**: `102,608` bytes (`12,826` 64-bit words) → **`12,061` decoded instructions**, **`0` decode errors**, `54` distinct opcodes
- **Opcode Histogram**: `alu64: 3,520` · `load: 3,317` · `jmp64: 2,474` · `store: 1,166` · `lddw: 765` · `ja: 630` · `call: 158` · `exit: 23` · `callx: 8`
- **Hotspots & Syscalls**: `3,546` basic blocks, **`10` real `rustc`/LLVM `u32` zero-extension chains (`lsh64 32; rsh64 32`)**, `166` call sites, `7` Solana syscalls (`sol_get_sysvar`, `sol_log_`, `sol_memcmp_`, `sol_memcpy_`, `sol_memset_`, `sol_panic_`, `sol_set_return_data`)
- **Verified `transfer_block` (PC `5183..5187`, bit-exact match with Firedancer / `lean-svm`)**:
  ```asm
  5183: 0x231f        sub64 r3, r2
  5184: 0xa0317b      stxdw [r1+160], r3
  5185: 0x29a81379    ldxdw r3, [r1+10664]
  5186: 0x230f        add64 r3, r2
  5187: 0x29a8317b    stxdw [r1+10664], r3
  ```

---

## Architecture & Trusted Computing Base (TCB)

Euclid OptProof separates **untrusted optimization** from **trusted mechanical verification**: even if the Python optimizer had a subtle register or aliasing bug, **no unsound binary can ever receive a valid certificate** because Lean 4's typechecker independently verifies the raw 64-bit sBPF bytecode words.

```mermaid
flowchart LR
    A["Input sBPF\n(Compiled .so or .s ASM)"] --> B["ELF64 Inspector & Untrusted\nMulti-Pass Peephole Optimizer\n(ALU + RLE/SLF/DSE + LLVM ZExt)"]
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

-- Memory-mutating Solana input-account handlers (6 kernels):
theorem opt_refines : Svm.Refines (AccountBufAt 32) refProg optProg
```

Under `Svm.Proof.Refine` and `EuclidOptProof/Base.lean`:
- `AccountBufAt n m` models Firedancer's `fd_vm_init` entry state: `m.pc = 0`, `m.frames = []`, `m.getReg 1 = inputRegionStart` (`0x400000000`), and input region `0` is a writable flat account buffer starting at `vaddrOffset = 0` with at least `n` bytes of data and reserved address space.
- For **every** syscall handler, environment, and 64-bit initial machine state $s$ (with arbitrary initial register values and arbitrary initial account-buffer bytes) satisfying the precondition, whenever `refProg` exits in state $s_1$, `optProg` exits in state $s_2$ such that:
  1. **Bit-exact return register**: `s₂.toMachine.getReg 0 = s₁.toMachine.getReg 0`,
  2. **Byte-for-byte identical Solana VM memory**: `s₂.toMachine.mem = s₁.toMachine.mem` (proved via zero-`sorry` `loadLE64`/`storeLE64` read-after-write, disjointness, dead-store overwrite, no-op writeback, and offset-sorted commutativity lemmas in `EuclidOptProof/Base.lean`), and
  3. **Provably non-increasing CU usage**: `s₁.cu ≤ s₂.cu`.

Every proof is compiled with `warningAsError = true` and audited via `#print axioms` permitting only Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the auxiliary axioms `bv_decide` generates for its natively evaluated LRAT check (`*._native.bv_decide.*`) and forbidding `sorryAx` and any hand-written axiom. Note that the `bv_decide` axioms mean those proofs trust Lean's compiler, not only its kernel; `lean-svm` itself uses the same mechanism for its p-token certificates.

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

### Run the Full 14-Kernel Verification Suite (`mode: suite`)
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

### 0. Patch a Deployed Binary In Place (real-binary results above)
```bash
python3 -m optproof.cli realpatch \
  lean_project/.lake/packages/svm/examples/p-token/spl_p_token-1.0.0.so \
  --out-dir reports/realpatch --lean-module PToken
(cd lean_project && lake build EuclidOptProof.RealPatch.PToken)       # check all 160 certificates
(cd harness/mollusk-diff && cargo build --release && \
  ./target/release/cuharness ORIGINAL.so PATCHED.so 100000 cases.csv)  # differential test in Agave
```

### 1. Run Full 14-Kernel Verification Suite + `spl_p_token-1.0.0.so` Audit
Optimizes all 14 Solana hot-path kernels (8 register + 6 memory), emits 28 ELF64 `.so` binaries (`artifacts/elf/<id>_{ref,opt}.so`), synthesizes and Lean-4-verifies all 14 modules, builds the entire `EuclidOptProof` Lean library, audits `spl_p_token-1.0.0.so` into `reports/ptoken_elf_audit.json`, and writes `reports/certificates/*.json` + `reports/optproof_summary.json`:

```bash
python3 -m optproof.cli run-suite
```

### 2. Inspect Any Production `rustc`/Pinocchio Compiled ELF64 `.so` Binary
Decodes 100% of `.text`, parses ELF64 symbols & external syscalls, computes opcode histograms, and scans LLVM/sBPF optimization hotspots:

```bash
python3 -m optproof.cli inspect-elf \
  lean_project/.lake/packages/svm/examples/p-token/spl_p_token-1.0.0.so \
  --out-json reports/ptoken_elf_audit.json
```

### 3. Extract `.text` (or `--symbol` / `--pc-range`), Optimize & Verify a Real ELF64 `.so` Binary
> The certificate treats the extracted code as a standalone program (only `r0` and memory are compared at `exit`). It is not a drop-in proof for a slice of a larger function; use `realpatch` for in-place patches.

Works seamlessly on both register and memory-mutating `.so` binaries:

```bash
python3 -m optproof.cli optimize-elf artifacts/elf/ptoken_transfer_debit_credit_ref.so --out-dir /tmp/optproof_out
python3 -m optproof.cli optimize-elf artifacts/elf/ptoken_transfer_debit_credit_ref.so --pc-range 0:15 --out-dir /tmp/optproof_slice
python3 -m optproof.cli optimize-elf path/to/program.so --symbol my_hot_fn --out-dir /tmp/optproof_sym
```

### 4. Optimize & Formally Verify Any Custom sBPF Assembly (`.s`)
Automatically detects register vs. account-buffer memory kernels (or override buffer size with `--mem-size`):

```bash
python3 -m optproof.cli optimize-asm path/to/kernel.s --name my_kernel --out-dir artifacts/custom
```

### 5. Re-Audit an Existing Lean 4 Kernel Proof
Re-runs `lake build` and `#print axioms` on an existing verified module:

```bash
python3 -m optproof.cli verify-proof lp_share_halve
python3 -m optproof.cli verify-proof ptoken_transfer_debit_credit --json
```

### 6. Whole-Library Lean 4 Build, Audit Terminal & QA Suite
```bash
# Re-verify every theorem in the entire Lean 4 project at once (warningAsError = true)
(cd lean_project && ~/.elan/bin/lake build EuclidOptProof)

# Generate the dark-mode HTML Audit Terminal, GitHub Pages mirror, and benchmark PNG chart
python3 -m optproof.dashboard

# Run the full adversarial QA, memory-corruption rejection, real ELF & soundness test suite
pytest -v tests/test_optproof.py
```

---

## Repository Layout

```text
euclid-optproof/
├── action.yml                # Reusable composite GitHub Action (`EuclidProofs/euclid-optproof@main`)
├── .github/workflows/
│   └── optproof-ci.yml       # Live Cloud Lean 4 CI (lake build, 14-kernel suite, pytest QA, artifacts)
├── optproof/
│   ├── sbpf.py               # Full sBPF v0–v3 decoder/codec (ALU/JMP/LOAD/STORE/LDDW/CALL/PQR), VM sim
│   ├── elf_inspect.py        # Production ELF64 `.so` inspector, symbol/PC extractor & LLVM hotspot scanner
│   ├── realpatch.py          # Layout-preserving in-place patcher for deployed .so files (zext_mov32, jump_thread, ja_exit)
│   ├── realpatch_lean.py     # Per-site Lean certificate generator + ELF word binding check
│   ├── optimizer.py          # Multi-pass sBPF peephole optimizer (ALU + RLE/SLF/DSE + LLVM zext) + fuzzer
│   ├── benchmarks.py         # 14 Solana kernels (8 reg + 6 mem) + register & memory adversarial pairs
│   ├── proof_gen.py          # Automated Lean 4 symbolic-execution & memory/bv_decide proof synthesizer
│   ├── verifier.py           # Real Lean 4 `lake build` runner, `#print axioms` auditor, cert emitter
│   ├── cli.py                # CLI (`run-suite`, `inspect-elf`, `optimize-asm`, `optimize-elf`, `verify-proof`)
│   ├── ci_report.py          # GitHub Actions PR comment & step summary Markdown generator
│   └── dashboard.py          # Interactive dark-mode Audit Terminal HTML & high-res chart generator
├── lean_project/
│   ├── lakefile.toml         # Lean 4 package (`warningAsError = true`, dep on `lean-svm @ b74f415`)
│   ├── EuclidOptProof.lean   # Umbrella library importing Base + all 14 Verified.* kernel modules
│   └── EuclidOptProof/
│       ├── Base.lean         # `AtEntry`, `AccountBufAt`, ByteArray/storeLE64/loadLE64 lemmas & tactics
│       ├── Verified/*.lean   # 14 synthetic-kernel refinement proofs
│       └── RealPatch/        # Basic.lean (generic window lemmas) + PToken.lean (160 site certificates)
├── artifacts/elf/            # 28 ELF64 `.so` binaries (`<id>_ref.so` & `<id>_opt.so`)
├── reports/
│   ├── optproof_summary.json # Master v3 aggregate benchmark, verification & real-ELF metrics
│   ├── ptoken_elf_audit.json # Full decoded audit of `spl_p_token-1.0.0.so` (108.6 KB, 0 decode errors)
│   ├── certificates/*.json   # 14 per-kernel SHA-256 proof certificates (repo-relative paths)
│   ├── optproof_report.html  # Interactive Audit Terminal
│   └── charts/               # High-DPI benchmark summary visuals
├── harness/mollusk-diff/    # Rust differential CU harness on Agave's runtime (Mollusk)
├── harness/mollusk-diff/     # Rust differential CU harness in Agave's runtime (Mollusk)
├── docs/                     # Synced GitHub Pages mirror (`index.html`, `.nojekyll`)
└── tests/
    └── test_optproof.py      # Adversarial formal-methods, real ELF, memory-corruption & CLI QA suite
```
