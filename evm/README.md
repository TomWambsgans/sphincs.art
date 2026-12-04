# EVM verifiers

The source of the site's "EVM gas" figures: one verifier per configuration (both parameter sets, every
lifetime, pruned and layered; 20 in all), and the gas of a call to each. In the file names, `P` is a pruned key
and `U` a layered one (the site's Pruning and Uniform modes).

- `gen.py` writes the verifiers (`src/`, inline assembly, the parameters as literals) and their tests
  (`test/`), taking the configurations from `scripts/scheme.py` and checking its signature sizes and hash
  counts against a reference implementation.
- A test checks a signature from that reference implementation and, for the signer-friendly configurations,
  one from the Rust crate (`crates/sphincs`), and logs the gas of the call. The signatures are inlined in the
  test files, which are committed. It then checks that the call is
  rejected with one bit flipped in every byte of the signature, with any bit of the key, the message or a
  WOTS+C counter flipped, with a signature one byte longer or shorter, with a bottom layer signed at a sum that
  is not the target, and with a signature made for a root that differs in one bit.
- `gas.json` holds the measured gas (the largest over a verifier's test signatures), with the compiler and
  Foundry versions. `scripts/scheme.py` reads it for `site/data.json`.

What is committed: `gen.py`, `src/`, `test/`, `gas.json` and `foundry.toml`. `evm/vectors/` is not: the Rust
example below writes it, `gen.py` reads it to inline the Rust signatures into the tests, and git ignores it.

To reproduce (Foundry, Python with pycryptodome):

```
forge test -vv                                              # in evm/: the committed verifiers and tests
cargo run --release --example evm_vectors -- evm/vectors    # the Rust signatures, into evm/vectors/ (ignored)
python3 evm/gen.py                                          # src/ and test/ again, from evm/vectors/
python3 evm/gen.py --measure                                # gas.json again
```

The verifiers are benchmarks, not audited contracts. The compact parameter set has no Rust implementation yet:
its verifiers are checked against the Python reference only.

For a caller:

- `verify` returns false for a signature it rejects and reverts on calldata it cannot decode: check both.
- One signature has many calldata encodings (padding, trailing bytes, another offset), and the holder of a key
  can sign a message several times (other WOTS+C counters): neither the calldata nor the signature identifies a
  message.
- The gas of `gas.json` is the difference between two `gasleft()` readings around a `staticcall` to the
  verifier from the test contract, the verifier's address warm (a first call warms it), measured with Foundry at
  the EVM version of `foundry.toml` (`cancun`). It counts the call and the verifier's execution, and no
  intrinsic transaction gas: the base and the calldata are added by `scripts/scheme.py`. A wallet
  contract that forwards the signature to a verifier it has not touched pays about 4,000 to 5,000 gas more.
- The assembly uses memory from 0 without allocating and ends in `return`: it is a function of its own contract,
  not code to inline.
