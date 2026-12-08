import Levels.G5.d82.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d82_0 : List Nat := [
  125829128, 243269752, 218104040, 340001096, 335806792, 335544528, 336068932, 322]

theorem go_G5_d82 : go DM_G5 306 117 82 LOT_G5 ((306 * 82 - 279 - 1) / 117) cert_G5_d82_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
