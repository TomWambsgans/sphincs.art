import FORS.Certificates.BuildLevels

/-! The certificate `s24h28_Lk27` (`Certificates/L191/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 28, layered (10 + 6 + 6 + 6), 27 FORS trees of height 10, 2,450,000,000 signatures, 159 bits. -/
def tab159_s24h28_Lk27 : PoisT := poisOf 168362718003200000009 220 111 255
    183151359543744006272716433609480868841704636711132496307557700

theorem tab159_s24h28_Lk27_ok : checkPT tab159_s24h28_Lk27 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h28_Lk27_ok : checkRateD 192 28 28 2450000000 730750818665451459101842416358141509827966271488 tab159_s24h28_Lk27 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h28_Lk27 : Opt := .F (buildOptD 192 28 28 27 10 tab159_s24h28_Lk27
    (1 / 3369993333393829974333376885877453834204643052817571560137951281152) 84454278802646149573135087432347164382359348752317044228096 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h28_Lk27_ok : checkOptD 192 28 28 27 10 tab159_s24h28_Lk27 small159_s24h28_Lk27 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h28_Lk27 : OptN := buildOptND 192 28 28 27 10 tab159_s24h28_Lk27

theorem near159_s24h28_Lk27_ok : checkOptN 28 27 10 tab159_s24h28_Lk27 near159_s24h28_Lk27 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h28_Lk27 : ℚ := 3 / 2

theorem check159_s24h28_Lk27_ok : ForsPotential.checkSmallSD 192 96 28 28 10 2450000000 730750818665451459101842416358141509827966271488 159 rho159_s24h28_Lk27 small159_s24h28_Lk27.cthr small159_s24h28_Lk27.B
    ((2 ^ 28 * near159_s24h28_Lk27.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
