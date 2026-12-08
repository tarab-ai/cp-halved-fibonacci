import Levels.G5.d108.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d108_0 : List Nat := [
  117440512, 234881136, 352321760, 327156048, 449053104, 444858800, 444596536, 445120940, 426]

theorem go_G5_d108 : go DM_G5 306 117 108 LOT_G5 ((306 * 108 - 279 - 1) / 117) cert_G5_d108_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
