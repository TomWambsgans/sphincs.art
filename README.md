# sphincs.art

Exploring leanSphincs: a hash-based stateless signature scheme for Post-Quantum Ethereum.

- [Website](https://sphincs.art/v3-beta/): the version of this repository, in beta ([sphincs.art](https://sphincs.art/) still serves v2.1)
- [Note (PDF)](https://github.com/TomWambsgans/sphincs.art/releases/download/doc-latest/leanSPHINCS.pdf)
- [Slides (PDF)](https://github.com/TomWambsgans/sphincs.art/releases/download/doc-latest/slides.pdf): the privacy of a pruned key.
- [Security proofs in Lean 4](formal/sphincs/README.md), for both parameter sets at the three security levels
- [Rust implementation](crates/sphincs) of the signer-friendly parameters at 127 bits: FORS under WOTS+C, pruned or layered
  keys (the site's Pruning and Uniform modes), over Keccak-256; leanVM's leanSPHINCS with two changes for speed
  (two secrets per derivation, for WOTS+C chain starts and FORS leaves, and a digest whose index comes first and
  randomizer last, so that a grinding attempt is one Keccak-f permutation).
- [EVM verifiers](evm): one per configuration, with the measured gas behind the site's figures.

Two parameter sets, both with lifetimes proved in Lean. Signer-friendly, for aggregation: WOTS+C chains of
length 4, fast key generation and signing. Compact, for a signature verified directly on the EVM: chains of
length 16 and taller FORS trees, smaller signatures; it has no Rust implementation yet
(`scripts/scheme.py` holds its parameters, `evm/` its verifiers).

Three security levels: 127, 159 and 191 bits, with hash values of 16, 20 and 24 bytes, proved in Lean for both
parameter sets. The Rust crate implements the signer-friendly set at 127 bits only; the two higher levels, like
the compact set, have their parameters in `scripts/scheme.py` and EVM verifiers with a Python reference in `evm/`.

## Credits

- [leanVM](https://github.com/leanEthereum/leanVM): the `sphincs` crate and the Lean security proof are adapted from it.
- Conduition: [hypertree pruning](https://conduition.io/cryptography/hypertree-pruning/).
- [Riva Labs](https://www.riva.xyz/): preparing FTS instances before the message, for hardware wallets
  and threshold signing.
