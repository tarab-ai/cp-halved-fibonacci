import Levels.G5.d95.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d95_0 : List Nat := [
  155189284, 272629908, 390070532, 394527100, 390332796, 390594936, 374]

theorem go_G5_d95 : go DM_G5 306 117 95 LOT_G5 ((306 * 95 - 279 - 1) / 117) cert_G5_d95_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
