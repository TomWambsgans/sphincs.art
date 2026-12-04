import FORS.Reduction.InternalizeGame
import FORS.GraphView.CountedGame

/-! The graph-view cost program of the deterministic-randomizer game. The randomizer base
`R0` of a message is read from a table `rnd` of full hash outputs indexed by message; its one
derivation hash call is charged as a one-unit tick, so the cost program preserves the joint law of output and original
hash cost whenever `rnd` holds the answers at the seed's randomizer-derivation inputs. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Det

variable [Params]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-- Randomizer-base derivation outputs (`R0`), by message. -/
abbrev RTable := Message → HashOutput

/-- One half of every randomizer derivation output, by message: the base randomizers, or the step
halves. -/
abbrev LTable := Message → Randomness

/-- The hash output whose first `n` bytes are `low`, followed by the first `32 - n` bytes of `high`
(the bits of `high` past the output are dropped): at 16 bytes, the output whose low half is `low` and
whose high half is `high`. -/
def joinHalves (low high : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (high.toNat * 2 ^ digestBits + low.toNat)

/-- The part of a step half that a hash output holds after its first `n` bytes: its low `256 - D`
bits, zero-extended. At 16 bytes it is the whole half. -/
def clipHigh (high : Randomness) : Randomness := upperHash (joinHalves 0 high)

theorem joinHalves_toNat (low high : Digest) :
    (joinHalves low high).toNat = (high.toNat * 2 ^ digestBits + low.toNat) % 2 ^ 256 := by
  rw [joinHalves, BitVec.toNat_ofNat]
  rfl

private theorem low_of_join {D l h : Nat} (hc : D = 128 ∨ D = 160 ∨ D = 192) (hl : l < 2 ^ D) :
    (h * 2 ^ D + l) % 2 ^ 256 % 2 ^ D = l := by
  rcases hc with rfl | rfl | rfl <;> omega

private theorem high_of_join {D l h : Nat} (hc : D = 128 ∨ D = 160 ∨ D = 192) (hl : l < 2 ^ D) :
    (h * 2 ^ D + l) % 2 ^ 256 / 2 ^ D % 2 ^ D = h % 2 ^ (256 - D) := by
  rcases hc with rfl | rfl | rfl <;> simp only [Nat.reduceSub] <;> omega

private theorem join_of_halves {D x : Nat} (hc : D = 128 ∨ D = 160 ∨ D = 192) (hx : x < 2 ^ 256) :
    (x / 2 ^ D % 2 ^ D * 2 ^ D + x % 2 ^ D) % 2 ^ 256 = x := by
  rcases hc with rfl | rfl | rfl <;> omega

private theorem join_of_clip {D l h : Nat} (hc : D = 128 ∨ D = 160 ∨ D = 192) :
    (h % 2 ^ (256 - D) * 2 ^ D + l) % 2 ^ 256 = (h * 2 ^ D + l) % 2 ^ 256 := by
  rcases hc with rfl | rfl | rfl <;> simp only [Nat.reduceSub] <;> omega

private theorem clip_add {D h u : Nat} (hc : D = 128 ∨ D = 160 ∨ D = 192) :
    (h + u) % 2 ^ D % 2 ^ (256 - D) = u % 2 ^ (256 - D) ↔ h % 2 ^ (256 - D) = 0 := by
  rcases hc with rfl | rfl | rfl <;> simp only [Nat.reduceSub] <;> omega

/-- The kept part of a step half is its low `256 - D` bits. -/
theorem clipHigh_toNat (high : Randomness) :
    (clipHigh high).toNat = high.toNat % 2 ^ (256 - digestBits) := by
  rw [clipHigh, SeedModel.upperHash_toNat, joinHalves_toNat]
  exact high_of_join digestBits_cases (0 : Digest).isLt

theorem truncateHash_joinHalves (low high : Digest) : truncateHash (joinHalves low high) = low := by
  apply BitVec.eq_of_toNat_eq
  rw [SeedModel.truncateHash_toNat, joinHalves_toNat]
  exact low_of_join digestBits_cases low.isLt

theorem upperHash_joinHalves (low high : Digest) :
    upperHash (joinHalves low high) = clipHigh high := by
  apply BitVec.eq_of_toNat_eq
  rw [clipHigh_toNat, SeedModel.upperHash_toNat, joinHalves_toNat]
  exact high_of_join digestBits_cases low.isLt

/-- At 16 bytes the whole step half is kept. -/
theorem clipHigh_eq (hD : digestBits = 128) (high : Randomness) : clipHigh high = high := by
  apply BitVec.eq_of_toNat_eq
  rw [clipHigh_toNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le high.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem joinHalves_truncate (x : HashOutput) : joinHalves (truncateHash x) (upperHash x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, SeedModel.truncateHash_toNat, SeedModel.upperHash_toNat]
  exact join_of_halves digestBits_cases x.isLt

/-- Only the kept part of the step half matters. -/
theorem joinHalves_clipHigh (low high : Digest) :
    joinHalves low (clipHigh high) = joinHalves low high := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, joinHalves_toNat, clipHigh_toNat]
  exact join_of_clip digestBits_cases

/-- Adding a step half changes the kept part of another one exactly when its own kept part is not
zero. -/
theorem clipHigh_add_eq_iff (high other : Randomness) :
    clipHigh (high + other) = clipHigh other ↔ clipHigh high = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, clipHigh_toNat, clipHigh_toNat, clipHigh_toNat,
    BitVec.toNat_add, show (0 : Randomness).toNat = 0 from by simp]
  exact clip_add digestBits_cases

theorem clipHigh_upperHash (x : HashOutput) : clipHigh (upperHash x) = upperHash x := by
  have h := upperHash_joinHalves (truncateHash x) (upperHash x)
  rw [joinHalves_truncate] at h
  exact h.symm

theorem clipHigh_clipHigh (high : Randomness) : clipHigh (clipHigh high) = clipHigh high :=
  clipHigh_upperHash _

/-- The randomizer table with base randomizers `lows` and step halves `highs`. -/
def joinTable (lows highs : LTable) : RTable := fun message => joinHalves (lows message) (highs message)

/-- At 16 bytes a randomizer table is a table of base randomizers and a table of step halves. -/
theorem joinTable_bijective (hD : digestBits = 128) :
    Function.Bijective (fun pair : LTable × LTable => joinTable pair.1 pair.2) := by
  refine ⟨fun a b h => ?_, fun rnd => ⟨(fun m => truncateHash (rnd m), fun m => upperHash (rnd m)), ?_⟩⟩
  · have hl : ∀ m, a.1 m = b.1 m := fun m => by
      have := congrArg (fun t : RTable => truncateHash (t m)) h
      simpa only [joinTable, truncateHash_joinHalves] using this
    have hh : ∀ m, a.2 m = b.2 m := fun m => by
      have := congrArg (fun t : RTable => upperHash (t m)) h
      simpa only [joinTable, upperHash_joinHalves, clipHigh_eq hD] using this
    exact Prod.ext (funext hl) (funext hh)
  · funext m
    exact joinHalves_truncate (rnd m)

theorem joinTable_update (lows highs : LTable) (message : Message) (low : Randomness) :
    joinTable (Function.update lows message low) highs =
      Function.update (joinTable lows highs) message (joinHalves low (highs message)) := by
  funext m
  by_cases h : m = message
  · subst h
    simp [joinTable]
  · simp [joinTable, Function.update_of_ne h]


/-- The deterministic signer in the graph view: charge the one derivation call of the randomizer
base and step, read them from the table, then scan. -/
noncomputable def signCostDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (message : Message) : OracleComp CostSpec (Option Signature) := do
  HiddenCost.tick 1
  signCostSourceLoop parameter data message (walkStep (upperHash (rnd message))) digestAttemptLimit
    (truncateHash (rnd message))

noncomputable def costInteractionDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) :=
  ordinaryCostSource.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) +
    QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
      (fun message => signCostDet parameter data rnd message)

noncomputable def costRestDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteractionDet parameter data rnd) (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

noncomputable def costGameDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  HiddenCost.tick Prefix.keygenHashCost
  costRestDet parameter data rnd adversary

/-- The deterministic signer from a scan of `attempts` trials starting at `start`. -/
def seededFrom (sk : Seeded.SecretKey) (message : Message) (step : Randomness) (attempts : Nat)
    (start : Randomness) : OracleComp HashSpec (Option Signature) := do
  let some (randomness, _) ← Seeded.signDigestLoop sk message step attempts start | return none
  Seeded.finishSign sk message randomness

theorem eval_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    evalWithAnswerFn f (deriveRandomizer prf parameter message : OracleComp HashSpec (Randomness × Randomness)) =
      (truncateHash (f (randomizerHashInput prf parameter message)),
        walkStep (upperHash (f (randomizerHashInput prf parameter message)))) := by
  simp only [deriveRandomizer, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

theorem hashCalls_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    hashCalls f (deriveRandomizer prf parameter message : OracleComp HashSpec (Randomness × Randomness)) = 1 := by
  simp only [deriveRandomizer, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure]

theorem eval_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn f (Seeded.signAttempt sk message randomness : OracleComp HashSpec (Option Index)) =
      if Landed sk.parameter (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall : OracleComp HashSpec HashOutput)))
      then some (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall : OracleComp HashSpec HashOutput)))
      else none := by
  simp only [Seeded.signAttempt, evalWithAnswerFn_bind]
  split <;> rfl

/-- The scan in the graph view and the seeded scan have the same joint output and cost law, from
any start. -/
theorem fixed_signCostDetLoop (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (message : Message) (step : Randomness) (attempts : Nat) (start : Randomness) :
    simulateQ (fixedCostSource f table) (signCostSourceLoop parameter data message step attempts start) =
      simulateQ (fixedWorldCost f) (liftM (seededFrom ⟨seed, parameter, data.root, prf⟩ message step attempts start) :
        OracleComp OracleWorld (Option Signature)) := by
  induction attempts generalizing start with
  | zero =>
      simp only [signCostSourceLoop, seededFrom, Seeded.signDigestLoop, pure_bind, simulateQ_pure,
        liftM_pure]
  | succ attempts ih =>
      have hX : seededFrom ⟨seed, parameter, data.root, prf⟩ message step (attempts + 1) start =
          (Seeded.signAttempt ⟨seed, parameter, data.root, prf⟩ message start :
              OracleComp HashSpec (Option Index)) >>= fun result =>
                match result with
                | some _ => Seeded.finishSign ⟨seed, parameter, data.root, prf⟩ message start
                | none => seededFrom ⟨seed, parameter, data.root, prf⟩ message step attempts (start + step) := by
        simp only [seededFrom, Seeded.signDigestLoop, bind_assoc]
        refine bind_congr fun result => ?_
        cases result <;> simp
      rw [fixedWorldCost_lift_hash, hX]
      simp only [signCostSourceLoop, simulateQ_bind, fixedCostSource_lift_hash,
        fixedWorldCost_lift_hash]
      simp only [evalWithAnswerFn_bind, hashCalls_bind, hashCalls_signAttempt, eval_signAttempt,
        hashCalls_messageDigestCall]
      by_cases hland : Landed parameter (blockIndex (evalWithAnswerFn f
        (messageDigestCall parameter data.root message start firstCall : OracleComp HashSpec HashOutput)))
      · have hland' : Landed parameter (digestIndex (evalWithAnswerFn f
            (messageDigest parameter data.root message start : OracleComp HashSpec MessageDigest))) := by
          simpa only [messageDigest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            Completeness.eval_sequenceFin, digestIndex_truncate] using hland
        apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, ← PMF.monad_pure_eq_pure, pure_bind]
        simp only [hland, ↓reduceIte,
          finishCostSource_correct f parameter seed data table hdata htable message start hland' prf,
          fixedWorldCost_lift_hash, WriterT.run_mk, ← PMF.monad_pure_eq_pure, map_pure, ← ofAdd_add]
      · apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, ← PMF.monad_pure_eq_pure, pure_bind]
        simp only [hland, ↓reduceIte, ih, fixedWorldCost_lift_hash, WriterT.run_mk,
          ← PMF.monad_pure_eq_pure, map_pure, ← ofAdd_add]

/-- The deterministic signer and its graph view have the same joint output and cost law. -/
theorem signCostDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (message : Message) :
    simulateQ (fixedCostSource f table) (signCostDet parameter data rnd message) =
      simulateQ (fixedWorldCost f) (liftM (Seeded.sign ⟨seed, parameter, data.root, prf⟩ message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) := by
  have hX : (Seeded.sign ⟨seed, parameter, data.root, prf⟩ message :
      OracleComp HashSpec (Option Signature)) =
      (deriveRandomizer prf parameter message : OracleComp HashSpec (Randomness × Randomness)) >>= fun walk =>
        seededFrom ⟨seed, parameter, data.root, prf⟩ message walk.2 digestAttemptLimit walk.1 := by
    rw [seededSign_eq]
    rfl
  rw [hX, fixedWorldCost_lift_hash]
  simp only [signCostDet, simulateQ_bind, fixedCostSource_tick,
    fixed_signCostDetLoop f parameter seed data table hdata htable prf, fixedWorldCost_lift_hash,
    evalWithAnswerFn_bind, hashCalls_bind, eval_deriveRandomizer, hashCalls_deriveRandomizer, hrnd]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind, map_pure, ← ofAdd_add]

theorem fixedCostSource_interactionDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message) :
    (fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd) =
      (fixedWorldCost f).writerTMapBase
        (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle ⟨seed, parameter, data.root, prf⟩) := by
  funext request
  cases request with
  | inl request =>
      change ((fixedCostSource f table).writerTMapBase
        (ordinaryCostSource.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)))) request = _
      rw [map_lift_query, fixedCostSource_ordinary]
      apply WriterT.ext
      change (fun value => (value, (∅ : QueryLog SigningSpec))) <$> fixedWorldCost f request =
        simulateQ (fixedWorldCost f) ((fun value => (value, (∅ : QueryLog SigningSpec))) <$>
          (liftM (OracleWorld.query request) : OracleComp OracleWorld _))
      rw [simulateQ_map, simulateQ_spec_query]
  | inr message =>
      change ((fixedCostSource f table).writerTMapBase
        (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
          (fun message => signCostDet parameter data rnd message))) message =
        ((fixedWorldCost f).writerTMapBase (signingOracle ⟨seed, parameter, data.root, prf⟩)) message
      rw [signingOracle, map_logging_query, map_logging_query]
      have hsign : (fun message => simulateQ (fixedCostSource f table)
          (signCostDet parameter data rnd message)) =
          (fun message => simulateQ (fixedWorldCost f)
            (liftM (Seeded.sign ⟨seed, parameter, data.root, prf⟩ message :
              OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature))) := by
        funext message
        exact signCostDet_correct f parameter seed data table hdata htable prf rnd hrnd message
      exact congrArg (fun impl : QueryImpl SigningSpec (AddWriterT Nat PMF) =>
        impl.withLogging message) hsign

theorem fixedCostSource_restDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (costRestDet parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (do
        let pk : PublicKey := ⟨data.root, parameter⟩
        let (forgery, log) ← (simulateQ (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle ⟨seed, parameter, data.root, prf⟩) (adversary.main pk)).run
        let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
        return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified) := by
  simp only [costRestDet, simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_interactionDet f parameter seed data table hdata htable prf rnd hrnd, fixedCostSource_lift_hash]

/-- Fixed-oracle equality for the complete deterministic game, with its original hash budget. -/
theorem costGameDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f (deriveParameter seed : OracleComp HashSpec PublicParameter) = parameter)
    (prf : HashOutput) (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (costGameDet parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (gameAfterSeedDet adversary seed) := by
  simp only [costGameDet, gameAfterSeedDet, simulateQ_bind, fixedCostSource_tick]
  rw [fixedWorldCost_keygen_graph f parameter seed data hdata hparameter prf hprf]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind]
  rw [fixedCostSource_restDet f parameter seed data table hdata htable prf rnd hrnd]
  simp only [simulateQ_bind, WriterT.run_bind]

end FORS.Security.Det
