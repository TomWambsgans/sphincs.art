import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_Lk32` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, layered (10 + 6 + 6 + 6), 32 FORS trees of height 11, 14,370,000,000 signatures, 159 bits. -/
def tab159_c24h28_Lk32 : PoisT := poisOf 987498880696320000009 220 215 255
    9500878124953457087832890903928833036474359

theorem tab159_c24h28_Lk32_ok : checkPT tab159_c24h28_Lk32 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_Lk32_ok : checkRateD 192 28 28 14370000000 730750818665451459101842416358141509827966271488 tab159_c24h28_Lk32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_Lk32 : Opt := .F (buildOptD 192 28 28 32 11 tab159_c24h28_Lk32
    (11863283 / 226156424291633194186662080095093570025917938800079226639565593765455331328) 477745547589168049345148768307604710207029393579242569072640 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_Lk32_ok : checkOptD 192 28 28 32 11 tab159_c24h28_Lk32 small159_c24h28_Lk32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_Lk32 : OptN := buildOptND 192 28 28 32 11 tab159_c24h28_Lk32

theorem near159_c24h28_Lk32_ok : checkOptN 28 32 11 tab159_c24h28_Lk32 near159_c24h28_Lk32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_Lk32 : ℚ := 3 / 2

theorem check159_c24h28_Lk32_ok : ForsPotential.checkSmallSD 192 48 28 28 11 14370000000 730750818665451459101842416358141509827966271488 159 rho159_c24h28_Lk32 small159_c24h28_Lk32.cthr small159_c24h28_Lk32.B
    ((2 ^ 28 * near159_c24h28_Lk32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
