import Levels.G6.d371.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G6_d371_0 : List Nat := [
  117440512, 92274800, 1552156108, 1552418252, 1547961804, 583008344, 1548223944, 1543767496, 1544029636, 1539573188, 1073742380, 1539835328, 1053033920, 1048839612, 1049101292, 1078461420,
  1074004968, 1074267140, 1026]

theorem go_G6_d371 : go DM_G6 1293 494 371 LOT_G6 ((1293 * 371 - 1490 - 1) / 494) cert_G6_d371_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
