import Levels.G5.d100.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d100_0 : List Nat := [
  146800668, 264241292, 381681916, 411042156, 415498640, 411304336, 411566476, 394]

theorem go_G5_d100 : go DM_G5 306 117 100 LOT_G5 ((306 * 100 - 279 - 1) / 117) cert_G5_d100_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
