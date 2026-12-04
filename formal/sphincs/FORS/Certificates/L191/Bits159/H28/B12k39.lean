import FORS.Certificates.BuildLevels

/-! The certificate `s24h28_b12k39` (`Certificates/L191/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 28, kept subtree height 12, 39 FORS trees of height 10, 280,300 signatures, 159 bits. -/
def tab159_s24h28_b12k39 : PoisT := poisOf 1262358975551951077369 220 244 255
    3211374979337657448030983384663657384

theorem tab159_s24h28_b12k39_ok : checkPT tab159_s24h28_b12k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h28_b12k39_ok : checkRateD 192 28 12 280300 730750818665451459101842416358141509827966271488 tab159_s24h28_b12k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h28_b12k39 : Opt := .F (buildOptD 192 28 12 39 10 tab159_s24h28_b12k39
    (14107901 / 3450873173395281893717377931138512726225554486085193277581262111899648) 401734511064747568885490523085290650630550748445698208825344 3
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h28_b12k39_ok : checkOptD 192 28 12 39 10 tab159_s24h28_b12k39 small159_s24h28_b12k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h28_b12k39 : OptN := buildOptND 192 28 12 39 10 tab159_s24h28_b12k39

theorem near159_s24h28_b12k39_ok : checkOptN 28 39 10 tab159_s24h28_b12k39 near159_s24h28_b12k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h28_b12k39 : ℚ := 3 / 2

theorem check159_s24h28_b12k39_ok : ForsPotential.checkSmallSD 192 96 28 12 10 280300 730750818665451459101842416358141509827966271488 159 rho159_s24h28_b12k39 small159_s24h28_b12k39.cthr small159_s24h28_b12k39.B
    ((2 ^ 12 * near159_s24h28_b12k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
