# EVM verifiers

The source of the site's "EVM gas" figures: one verifier per configuration (three security levels, both
parameter sets, every lifetime, pruned and layered; 60 in all), and the gas of a call to each. In the file
names, `P` is a pruned key and `U` a layered one (the site's Pruning and Uniform modes). The levels are 127 bits
(hash values of n = 16 bytes: `SignerP24`, ..., `CompactU32`), 159 bits (n = 20: `Signer159P24`, ...) and
191 bits (n = 24: `Signer191P24`, ...).

- `gen.py` writes the verifiers (`src/`, inline assembly, the parameters as literals) and their tests
  (`test/`), taking the configurations from `scripts/scheme.py` and checking its signature sizes and hash
  counts against a reference implementation.
- A test checks a signature from that reference implementation and, for the signer-friendly configurations of
  127 bits, one from the Rust crate (`crates/sphincs`), and logs the gas of the call. The signatures are inlined
  in the test files, which are committed. It then checks that the call is
  rejected with one bit flipped in every byte of the signature, with any bit of the key, the message or a
  WOTS+C counter flipped, with a signature one byte longer or shorter, with a bottom layer signed at a sum that
  is not the target, and with a signature made for a root that differs in one bit. Above 127 bits the key is two
  words: any bit of either, and anything in the bytes of them that must be zero, is rejected too.
- `gas.json` holds the measured gas (the largest over a verifier's test signatures), with the compiler and
  Foundry versions. `scripts/scheme.py` reads it for `site/data.json`. An entry above 127 bits also has its
  `level` and `n`.

What is committed: `gen.py`, `src/`, `test/`, `gas.json` and `foundry.toml`. `evm/vectors/` is not: the Rust
example below writes it, `gen.py` reads it to inline the Rust signatures into the tests, and git ignores it.

To reproduce (Foundry, Python with pycryptodome):

```
forge test -vv                                              # in evm/: the committed verifiers and tests
cargo run --release --example evm_vectors -- evm/vectors    # the Rust signatures, into evm/vectors/ (ignored)
python3 evm/gen.py                                          # src/ and test/ again, from evm/vectors/
python3 evm/gen.py --measure                                # gas.json again
```

The verifiers are benchmarks, not audited contracts. The compact parameter set and the levels above 127 bits
have no Rust implementation yet: their verifiers are checked against the Python reference only.

For a caller:

- `verify` returns false for a signature it rejects and reverts on calldata it cannot decode: check both.
- At 127 bits the key is one word, P then the root: `verify(bytes32 pk, bytes32 m, bytes sig)`. Above, it is
  two, `verify(bytes32 P, bytes32 root, bytes32 m, bytes sig)`: P and the root (20 or 24 bytes) are at the start
  of their words and the 12 or 8 bytes after them must be zero, so a key has one encoding; `verify` returns
  false otherwise.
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
