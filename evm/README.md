# EVM verifiers

The source of the site's "EVM gas" figures: one verifier per Keccak-256 configuration (both parameter sets,
every lifetime, pruned and uniform; 20 in all), and the gas of a call to each.

- `gen.py` writes the verifiers (`src/`, inline assembly, the parameters as literals) and their tests
  (`test/`), taking the configurations from `scripts/scheme.py` and checking its signature sizes and hash
  counts against a reference implementation.
- A test checks a signature from that reference implementation and, for the signer-friendly configurations,
  one from the Rust crate (`crates/sphincs`), and logs the gas of the call. It then checks that the call is
  rejected with one bit flipped in every byte of the signature, with any bit of the key, the message or a
  WOTS+C counter flipped, with a signature one byte longer or shorter, with a bottom layer signed at a sum that
  is not the target, and with a signature made for a root that differs in one bit.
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

For a caller:

- `verify` returns false for a signature it rejects and reverts on calldata it cannot decode: check both.
- One signature has many calldata encodings (padding, trailing bytes, another offset), and the holder of a key
  can sign a message several times (other WOTS+C counters): neither the calldata nor the signature identifies a
  message.
- The gas of `gas.json` is that of a transaction sent to the verifier, plus the call (136 gas). A wallet
  contract that forwards the signature to a verifier it has not touched pays about 4,000 to 5,000 gas more.
- The assembly uses memory from 0 without allocating and ends in `return`: it is a function of its own contract,
  not code to inline.
