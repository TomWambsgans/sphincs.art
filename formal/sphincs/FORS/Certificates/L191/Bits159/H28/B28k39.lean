import FORS.Certificates.BuildLevels

/-! The certificate `s24h28_b28k39` (`Certificates/L191/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 28, full key, 39 FORS trees of height 10, 12,770,000,000 signatures, 159 bits. -/
def tab159_s24h28_b28k39 : PoisT := poisOf 877547717918720000009 220 204 255
    3684347449649812667381884862070244899690683780

theorem tab159_s24h28_b28k39_ok : checkPT tab159_s24h28_b28k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h28_b28k39_ok : checkRateD 192 28 28 12770000000 730750818665451459101842416358141509827966271488 tab159_s24h28_b28k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h28_b28k39 : Opt := .F (buildOptD 192 28 28 39 10 tab159_s24h28_b28k39
    (19951585 / 226156424291633194186662080095093570025917938800079226639565593765455331328) 284069192148907883957062284301450021605751036088057040207872 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h28_b28k39_ok : checkOptD 192 28 28 39 10 tab159_s24h28_b28k39 small159_s24h28_b28k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h28_b28k39 : OptN := buildOptND 192 28 28 39 10 tab159_s24h28_b28k39

theorem near159_s24h28_b28k39_ok : checkOptN 28 39 10 tab159_s24h28_b28k39 near159_s24h28_b28k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h28_b28k39 : ℚ := 3 / 2

theorem check159_s24h28_b28k39_ok : ForsPotential.checkSmallSD 192 96 28 28 10 12770000000 730750818665451459101842416358141509827966271488 159 rho159_s24h28_b28k39 small159_s24h28_b28k39.cthr small159_s24h28_b28k39.B
    ((2 ^ 28 * near159_s24h28_b28k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
