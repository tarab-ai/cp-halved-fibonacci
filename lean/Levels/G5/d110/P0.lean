import Levels.G5.d110.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d110_0 : List Nat := [
  117440512, 234881136, 352321760, 327156048, 457441720, 457703864, 453247416, 444596536, 453509556, 449053108, 444858800, 448790952, 430]

theorem go_G5_d110 : go DM_G5 306 117 110 LOT_G5 ((306 * 110 - 279 - 1) / 117) cert_G5_d110_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
