import FORS.Certificates.H20.B20.Data

/-! The certificate `h20_b20` (`Certificates/H20.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h20_b20_ok : checkPT tab_h20_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h20_b20_ok : checkRate 20 20 17650000 939906129562517687472972752270393344 tab_h20_b20 = true := by decide +kernel

theorem small_h20_b20_ok : checkOpt 20 20 24 10 tab_h20_b20 small_h20_b20 = true :=
    by decide +kernel

theorem near_h20_b20_ok : checkOptN 20 24 10 tab_h20_b20 near_h20_b20 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h20_b20_ok : ForsPotential.checkSmallF 20 20 10 17650000 939906129562517687472972752270393344 rho_h20_b20 small_h20_b20.cthr small_h20_b20.B
    ((2 ^ 20 * near_h20_b20.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h20_b20_0_ok : checkPT tabc_h20_b20_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
