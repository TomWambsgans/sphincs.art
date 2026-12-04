# sphincs.art

Exploring leanSphincs: a hash-based stateless signature scheme for Post-Quantum Ethereum.

- [Website](https://sphincs.art/)
- [Note (PDF)](https://github.com/TomWambsgans/sphincs.art/releases/download/doc-latest/leanSPHINCS.pdf)
- [Slides (PDF)](https://github.com/TomWambsgans/sphincs.art/releases/download/doc-latest/slides.pdf): the privacy of a pruned key.
- [Security proofs in Lean 4](formal/sphincs/README.md), for the signer-friendly parameters
- [Rust implementation](crates/sphincs) of the signer-friendly parameters: FORS under WOTS+C, pruned or layered
  keys, over Keccak-256, BLAKE2s or SHA-256; leanVM's leanSPHINCS with two changes for speed (two secrets per derivation, for WOTS+C chain
  starts and FORS leaves, and a digest whose index comes first and randomizer last, so that a grinding attempt
  is one compression).
- [EVM verifiers](evm): one per Keccak-256 configuration, with the measured gas behind the site's figures.

Two parameter sets. Signer-friendly, for aggregation: WOTS+C chains of length 4, fast key generation and signing,
lifetimes proved in Lean. Compact, for a signature verified directly on the EVM: chains of length 16 and taller
FORS trees, smaller signatures, Keccak-256 only; its lifetimes are those the proofs' certificate generator
certifies (`scripts/compact_limits.py`), not checked in Lean yet, and it has no Rust implementation yet
(`scripts/scheme.py` holds its parameters, `evm/` its verifiers).

## Credits

- [leanVM](https://github.com/leanEthereum/leanVM): the `sphincs` crate and the Lean security proof are adapted from it.
- Conduition: [hypertree pruning](https://conduition.io/cryptography/hypertree-pruning/).
- [Riva Labs](https://www.riva.xyz/): preparing FTS instances before the message, for hardware wallets
  and threshold signing.
