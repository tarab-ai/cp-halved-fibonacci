import Levels.G7.d2026.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G7_d2026_10 : List Nat := [
  7842]

theorem go_G7_d2026 : go DM_G7 5474 2091 2026 LOT_G7 ((5474 * 2026 - 7599 - 1) / 2091) cert_G7_d2026_10 E_G7_d2026_10 [] = true := by
  decide +kernel

end IndexCert.Levels
