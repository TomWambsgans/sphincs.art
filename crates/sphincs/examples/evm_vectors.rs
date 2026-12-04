//! Test vectors for the EVM verifiers of `evm/`: a key, a message and a signature of every
//! Keccak-256 configuration of the crate, one JSON file each (`pk`, `m`, `sig` in hex), named as
//! `evm/gen.py` names its verifiers. The pruned keys keep a subtree of height 8, which the verifier
//! does not see.
//!
//! `cargo run --release --example evm_vectors -- evm/vectors`

use sphincs::*;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let dir = std::env::args().nth(1).expect("the output directory");
    std::fs::create_dir_all(&dir).unwrap();
    let m: Message = std::array::from_fn(|i| (3 * i + 1) as u8);
    for lifetime in [24, 26, 28, 30, 32] {
        for (name, cfg) in [
            (format!("SignerP{lifetime}"), Config::pruned(HashFn::Keccak256, lifetime, 8)),
            (format!("SignerU{lifetime}"), Config::uniform(HashFn::Keccak256, lifetime)),
        ] {
            let (sk, pk) = key_gen(&cfg, &[7u8; 32]);
            let sig = sign(&sk, &m);
            assert!(verify(&cfg, &pk, &m, &sig).is_ok());
            let json = format!("{{\"pk\":\"{}\",\"m\":\"{}\",\"sig\":\"{}\"}}\n", hex(&pk.to_bytes()), hex(&m), hex(&sig.to_bytes()));
            std::fs::write(format!("{dir}/{name}.json"), json).unwrap();
            println!("{name}: {} bytes", sig.to_bytes().len());
        }
    }
}
