# sphincs.art

The website of leanSphincs, a stateless hash-based signature scheme for post-quantum Ethereum, served at
[sphincs.art](https://sphincs.art/): [index.html](index.html), with its figures in [data.json](data.json).

The scheme, its Lean 4 security proof, the EVM verifier and the reference signer are in
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).

`python3 serve.py` serves the page locally. A push to `main` deploys it
([.github/workflows/pages.yml](.github/workflows/pages.yml)); the old paths (`/v1/`, `/v2/`, `/v3-beta/`, …)
redirect to it. Earlier versions are in the git history.

MIT or Apache-2.0.
