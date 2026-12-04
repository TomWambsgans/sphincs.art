import FORS

/-!
Axiom guards. The `#print axioms` below pin the twelve collections of main theorems (the level of 127
bits at 127 and 100 bits, the level of 159 bits at 159 and 127 bits, the level of 191 bits at 191 and
159 bits, each for the two parameter sets), the 250 bits of the seed (`seed_secure`), the 60 size and
60 cost theorems of `Configurations` (20 and 20 per level) and the theorems the documentation cites.
The last command checks every declaration of every `FORS` module (`FORS.lean` imports all of them)
and fails if one depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, such
as the `sorryAx` of `sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'FORS.requestedSecurity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity

/-- info: 'FORS.SeedGame.seed_secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.SeedGame.seed_secure

/-- info: 'FORS.requestedSecurity100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity100

/-- info: 'FORS.requestedSecurityCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurityCompact

/-- info: 'FORS.requestedSecurityCompact100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurityCompact100

/-- info: 'FORS.requestedSecurity159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity159

/-- info: 'FORS.requestedSecurity159Compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity159Compact

/-- info: 'FORS.requestedSecurity159_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity159_127

/-- info: 'FORS.requestedSecurity159Compact_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity159Compact_127

/-- info: 'FORS.requestedSecurity191' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity191

/-- info: 'FORS.requestedSecurity191Compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity191Compact

/-- info: 'FORS.requestedSecurity191_159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity191_159

/-- info: 'FORS.requestedSecurity191Compact_159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.requestedSecurity191Compact_159

/-- info: 'FORS.h24_layered_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.h24_layered_k19

/-- info: 'FORS.Security.SWRoute.detSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.SWRoute.detSW

/-- info: 'FORS.Configurations.keccak256_compact_h22_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h22_pruned_k13

/-- info: 'FORS.Configurations.keccak256_compact_h24_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h24_pruned_k13

/-- info: 'FORS.Configurations.keccak256_compact_h26_layered_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h26_layered_k13

/-- info: 'FORS.Configurations.keccak256_compact_h26_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h26_pruned_k13

/-- info: 'FORS.Configurations.keccak256_compact_h28_layered_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_layered_k13

/-- info: 'FORS.Configurations.keccak256_compact_h28_layered_k15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_layered_k15

/-- info: 'FORS.Configurations.keccak256_compact_h28_layered_k17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_layered_k17

/-- info: 'FORS.Configurations.keccak256_compact_h28_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_layered_k21

/-- info: 'FORS.Configurations.keccak256_compact_h28_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_pruned_k13

/-- info: 'FORS.Configurations.keccak256_compact_h28_pruned_k16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_compact_h28_pruned_k16

/-- info: 'FORS.Configurations.size_compact_h22_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h22_pruned_k13

/-- info: 'FORS.Configurations.size_compact_h24_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h24_pruned_k13

/-- info: 'FORS.Configurations.size_compact_h26_layered_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h26_layered_k13

/-- info: 'FORS.Configurations.size_compact_h26_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h26_pruned_k13

/-- info: 'FORS.Configurations.size_compact_h28_layered_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_layered_k13

/-- info: 'FORS.Configurations.size_compact_h28_layered_k15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_layered_k15

/-- info: 'FORS.Configurations.size_compact_h28_layered_k17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_layered_k17

/-- info: 'FORS.Configurations.size_compact_h28_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_layered_k21

/-- info: 'FORS.Configurations.size_compact_h28_pruned_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_pruned_k13

/-- info: 'FORS.Configurations.size_compact_h28_pruned_k16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_compact_h28_pruned_k16

/-- info: 'FORS.Configurations.keccak256_h20_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h20_pruned_k24

/-- info: 'FORS.Configurations.keccak256_h22_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h22_pruned_k24

/-- info: 'FORS.Configurations.keccak256_h24_layered_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h24_layered_k19

/-- info: 'FORS.Configurations.keccak256_h24_layered_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h24_layered_k23

/-- info: 'FORS.Configurations.keccak256_h24_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h24_layered_k24

/-- info: 'FORS.Configurations.keccak256_h24_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h24_pruned_k24

/-- info: 'FORS.Configurations.keccak256_h26_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h26_layered_k24

/-- info: 'FORS.Configurations.keccak256_h26_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h26_pruned_k24

/-- info: 'FORS.Configurations.keccak256_h28_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h28_layered_k24

/-- info: 'FORS.Configurations.keccak256_h28_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_h28_pruned_k24

/-- info: 'FORS.Configurations.size_h20_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h20_pruned_k24

/-- info: 'FORS.Configurations.size_h22_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h22_pruned_k24

/-- info: 'FORS.Configurations.size_h24_layered_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h24_layered_k19

/-- info: 'FORS.Configurations.size_h24_layered_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h24_layered_k23

/-- info: 'FORS.Configurations.size_h24_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h24_layered_k24

/-- info: 'FORS.Configurations.size_h24_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h24_pruned_k24

/-- info: 'FORS.Configurations.size_h26_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h26_layered_k24

/-- info: 'FORS.Configurations.size_h26_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h26_pruned_k24

/-- info: 'FORS.Configurations.size_h28_layered_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h28_layered_k24

/-- info: 'FORS.Configurations.size_h28_pruned_k24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_h28_pruned_k24

/-- info: 'FORS.Configurations.keccak256_l159_compact_h22_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h22_pruned_k19

/-- info: 'FORS.Configurations.keccak256_l159_compact_h24_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h24_pruned_k19

/-- info: 'FORS.Configurations.keccak256_l159_compact_h26_layered_k17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h26_layered_k17

/-- info: 'FORS.Configurations.keccak256_l159_compact_h26_layered_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h26_layered_k19

/-- info: 'FORS.Configurations.keccak256_l159_compact_h26_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h26_layered_k21

/-- info: 'FORS.Configurations.keccak256_l159_compact_h26_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h26_layered_k26

/-- info: 'FORS.Configurations.keccak256_l159_compact_h26_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h26_pruned_k19

/-- info: 'FORS.Configurations.keccak256_l159_compact_h28_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h28_layered_k26

/-- info: 'FORS.Configurations.keccak256_l159_compact_h28_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h28_pruned_k19

/-- info: 'FORS.Configurations.keccak256_l159_compact_h28_pruned_k22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_compact_h28_pruned_k22

/-- info: 'FORS.Configurations.keccak256_l159_h20_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h20_pruned_k32

/-- info: 'FORS.Configurations.keccak256_l159_h22_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h22_pruned_k32

/-- info: 'FORS.Configurations.keccak256_l159_h24_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h24_layered_k26

/-- info: 'FORS.Configurations.keccak256_l159_h24_layered_k30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h24_layered_k30

/-- info: 'FORS.Configurations.keccak256_l159_h24_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h24_pruned_k32

/-- info: 'FORS.Configurations.keccak256_l159_h26_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h26_pruned_k32

/-- info: 'FORS.Configurations.keccak256_l159_h28_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h28_layered_k21

/-- info: 'FORS.Configurations.keccak256_l159_h28_layered_k22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h28_layered_k22

/-- info: 'FORS.Configurations.keccak256_l159_h28_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h28_layered_k32

/-- info: 'FORS.Configurations.keccak256_l159_h28_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l159_h28_pruned_k32

/-- info: 'FORS.Configurations.keccak256_l191_compact_h22_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h22_pruned_k23

/-- info: 'FORS.Configurations.keccak256_l191_compact_h24_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h24_pruned_k23

/-- info: 'FORS.Configurations.keccak256_l191_compact_h26_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h26_layered_k21

/-- info: 'FORS.Configurations.keccak256_l191_compact_h26_layered_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h26_layered_k23

/-- info: 'FORS.Configurations.keccak256_l191_compact_h26_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h26_layered_k26

/-- info: 'FORS.Configurations.keccak256_l191_compact_h26_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h26_pruned_k23

/-- info: 'FORS.Configurations.keccak256_l191_compact_h28_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h28_layered_k26

/-- info: 'FORS.Configurations.keccak256_l191_compact_h28_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h28_layered_k32

/-- info: 'FORS.Configurations.keccak256_l191_compact_h28_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h28_pruned_k23

/-- info: 'FORS.Configurations.keccak256_l191_compact_h28_pruned_k27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_compact_h28_pruned_k27

/-- info: 'FORS.Configurations.keccak256_l191_h20_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h20_pruned_k39

/-- info: 'FORS.Configurations.keccak256_l191_h22_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h22_pruned_k39

/-- info: 'FORS.Configurations.keccak256_l191_h24_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h24_layered_k32

/-- info: 'FORS.Configurations.keccak256_l191_h24_layered_k37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h24_layered_k37

/-- info: 'FORS.Configurations.keccak256_l191_h24_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h24_pruned_k39

/-- info: 'FORS.Configurations.keccak256_l191_h26_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h26_pruned_k39

/-- info: 'FORS.Configurations.keccak256_l191_h28_layered_k27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h28_layered_k27

/-- info: 'FORS.Configurations.keccak256_l191_h28_layered_k31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h28_layered_k31

/-- info: 'FORS.Configurations.keccak256_l191_h28_layered_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h28_layered_k39

/-- info: 'FORS.Configurations.keccak256_l191_h28_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.keccak256_l191_h28_pruned_k39

/-- info: 'FORS.Configurations.size_l159_compact_h22_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h22_pruned_k19

/-- info: 'FORS.Configurations.size_l159_compact_h24_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h24_pruned_k19

/-- info: 'FORS.Configurations.size_l159_compact_h26_layered_k17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h26_layered_k17

/-- info: 'FORS.Configurations.size_l159_compact_h26_layered_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h26_layered_k19

/-- info: 'FORS.Configurations.size_l159_compact_h26_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h26_layered_k21

/-- info: 'FORS.Configurations.size_l159_compact_h26_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h26_layered_k26

/-- info: 'FORS.Configurations.size_l159_compact_h26_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h26_pruned_k19

/-- info: 'FORS.Configurations.size_l159_compact_h28_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h28_layered_k26

/-- info: 'FORS.Configurations.size_l159_compact_h28_pruned_k19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h28_pruned_k19

/-- info: 'FORS.Configurations.size_l159_compact_h28_pruned_k22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_compact_h28_pruned_k22

/-- info: 'FORS.Configurations.size_l159_h20_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h20_pruned_k32

/-- info: 'FORS.Configurations.size_l159_h22_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h22_pruned_k32

/-- info: 'FORS.Configurations.size_l159_h24_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h24_layered_k26

/-- info: 'FORS.Configurations.size_l159_h24_layered_k30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h24_layered_k30

/-- info: 'FORS.Configurations.size_l159_h24_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h24_pruned_k32

/-- info: 'FORS.Configurations.size_l159_h26_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h26_pruned_k32

/-- info: 'FORS.Configurations.size_l159_h28_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h28_layered_k21

/-- info: 'FORS.Configurations.size_l159_h28_layered_k22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h28_layered_k22

/-- info: 'FORS.Configurations.size_l159_h28_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h28_layered_k32

/-- info: 'FORS.Configurations.size_l159_h28_pruned_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l159_h28_pruned_k32

/-- info: 'FORS.Configurations.size_l191_compact_h22_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h22_pruned_k23

/-- info: 'FORS.Configurations.size_l191_compact_h24_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h24_pruned_k23

/-- info: 'FORS.Configurations.size_l191_compact_h26_layered_k21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h26_layered_k21

/-- info: 'FORS.Configurations.size_l191_compact_h26_layered_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h26_layered_k23

/-- info: 'FORS.Configurations.size_l191_compact_h26_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h26_layered_k26

/-- info: 'FORS.Configurations.size_l191_compact_h26_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h26_pruned_k23

/-- info: 'FORS.Configurations.size_l191_compact_h28_layered_k26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h28_layered_k26

/-- info: 'FORS.Configurations.size_l191_compact_h28_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h28_layered_k32

/-- info: 'FORS.Configurations.size_l191_compact_h28_pruned_k23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h28_pruned_k23

/-- info: 'FORS.Configurations.size_l191_compact_h28_pruned_k27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_compact_h28_pruned_k27

/-- info: 'FORS.Configurations.size_l191_h20_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h20_pruned_k39

/-- info: 'FORS.Configurations.size_l191_h22_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h22_pruned_k39

/-- info: 'FORS.Configurations.size_l191_h24_layered_k32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h24_layered_k32

/-- info: 'FORS.Configurations.size_l191_h24_layered_k37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h24_layered_k37

/-- info: 'FORS.Configurations.size_l191_h24_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h24_pruned_k39

/-- info: 'FORS.Configurations.size_l191_h26_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h26_pruned_k39

/-- info: 'FORS.Configurations.size_l191_h28_layered_k27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h28_layered_k27

/-- info: 'FORS.Configurations.size_l191_h28_layered_k31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h28_layered_k31

/-- info: 'FORS.Configurations.size_l191_h28_layered_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h28_layered_k39

/-- info: 'FORS.Configurations.size_l191_h28_pruned_k39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Configurations.size_l191_h28_pruned_k39

/-- info: 'FORS.Security.ForsPotential.det_bitsFH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.det_bitsFH

/-- info: 'FORS.Security.ForsPotential.det_bitsFHD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.det_bitsFHD

/-- info: 'FORS.Security.ForsPotential.det_bitsSD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.det_bitsSD

/-- info: 'FORS.Security.Det.forgeAdvantage_le_seedFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.Det.forgeAdvantage_le_seedFree

/-- info: 'FORS.Security.Det.evalDist_rtable_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.Det.evalDist_rtable_split

/-- info: 'FORS.Security.DetValue.avg_advDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.DetValue.avg_advDet

/-- info: 'FORS.Security.SeedCoupling.evalDist_prepared_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.SeedCoupling.evalDist_prepared_continuation

/-- info: 'FORS.Security.SignatureWitness.accepted_full_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.SignatureWitness.accepted_full_classification

/-- info: 'FORS.Security.Fors.recover_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.Fors.recover_classification

/-- info: 'FORS.Security.HiddenBridge.win_implies_badA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.HiddenBridge.win_implies_badA

/-- info: 'FORS.Security.Prefix.hashCalls_keygenFromSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.Prefix.hashCalls_keygenFromSeed

/-- info: 'FORS.Security.GraphView.hashCalls_finishSign_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.GraphView.hashCalls_finishSign_exact

/-- info: 'FORS.Security.GraphView.scan_boundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.GraphView.scan_boundW

/-- info: 'FORS.LoopWalk.creation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.LoopWalk.creation_le

/-- info: 'FORS.Security.H0.lam_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.H0.lam_start

/-- info: 'FORS.Security.ForsPotential.sign_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.sign_term

/-- info: 'FORS.Security.PrunedGraph.keyActive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.PrunedGraph.keyActive_iff

/-- info: 'FORS.Security.ForsPotential.expectedFail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.expectedFail_le

/-- info: 'FORS.Security.verified_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.verified_layers

/-- info: 'FORS.Security.PotentialA.smallRoute_potentialF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.PotentialA.smallRoute_potentialF

/-- info: 'FORS.Security.ForsPotential.reveal_le_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.reveal_le_all

/-- info: 'FORS.Security.ForsPotential.arm_paysF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.arm_paysF

/-- info: 'FORS.Security.ForsPotential.sample_boundF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.sample_boundF

/-- info: 'FORS.Security.ForsPotential.det_smallF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.det_smallF

/-- info: 'FORS.Security.ForsPotential.det_largeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.ForsPotential.det_largeW

/-- info: 'FORS.Concrete.digestSplit_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Concrete.digestSplit_bijective

/-- info: 'FORS.Security.fieldInput_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.fieldInput_injective

/-- info: 'FORS.Security.hashFields_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Security.hashFields_injective

/-- info: 'FORS.walk_iterate_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.walk_iterate_ne

/-- info: 'FORS.Completeness.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Completeness.correct

/-- info: 'FORS.Completeness.eval_treeFold_pruned_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Completeness.eval_treeFold_pruned_path

/-- info: 'FORS.signature_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.signature_size

/-- info: 'FORS.Cost.verification_compressions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FORS.Cost.verification_compressions

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless (`FORS).isPrefixOf env.header.moduleNames[i] do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
