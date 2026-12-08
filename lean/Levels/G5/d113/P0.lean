import Levels.G5.d113.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d113_0 : List Nat := [
  117440512, 234881136, 352321760, 469762384, 473956800, 454]

theorem go_G5_d113 : go DM_G5 306 117 113 LOT_G5 ((306 * 113 - 279 - 1) / 117) cert_G5_d113_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
