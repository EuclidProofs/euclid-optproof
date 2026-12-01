# mollusk-diff — differential test of a patched program in Agave's runtime

Runs the same randomized SPL-Token instructions (17 instruction types, success and
error paths: wrong signer, insufficient funds, frozen accounts, mint mismatch,
wrong decimals, …) against two ELFs inside Agave's real program runtime via
[Mollusk](https://github.com/anza-xyz/mollusk), and checks that the program result,
return data and every resulting account are byte-for-byte identical while the
patched binary never uses more compute units.

```bash
cargo build --release            # add --ignore-rust-version on rustc < 1.98.1
./target/release/cuharness ORIGINAL.so PATCHED.so 100000 cases.csv > summary.json
```

Latest result: `reports/realpatch/differential_100k.json`.
