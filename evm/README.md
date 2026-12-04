# EVM verifiers

The source of the site's "EVM gas" figures: one verifier per Keccak-256 configuration (both parameter sets,
every lifetime, pruned and uniform; 20 in all), and the gas of a call to each.

- `gen.py` writes the verifiers (`src/`, inline assembly, the parameters as literals) and their tests
  (`test/`), taking the configurations from `scripts/scheme.py` and checking its signature sizes and hash
  counts against a reference implementation.
- A test checks a signature from that reference implementation and, for the signer-friendly configurations,
  one from the Rust crate (`crates/sphincs`); it rejects tampered signatures, another message and another key,
  and logs the gas of the call.
- `gas.json` holds the measured gas, with the compiler and Foundry versions. `scripts/scheme.py` reads it for
  `site/data.json`.

To reproduce (Foundry, Python with pycryptodome):

```
forge test -vv                                              # in evm/: the committed verifiers and vectors
cargo run --release --example evm_vectors -- evm/vectors    # the Rust signatures
python3 evm/gen.py                                          # src/ and test/ again
python3 evm/gen.py --measure                                # gas.json again
```

The verifiers are benchmarks, not audited contracts. The compact parameter set has no Rust implementation yet:
its verifiers are checked against the Python reference only.
