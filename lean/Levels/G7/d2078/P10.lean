import Levels.G7.d2078.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G7_d2078_10 : List Nat := [
  8426626912, 8426889064, 8427151208, 8038]

theorem go_G7_d2078 : go DM_G7 5474 2091 2078 LOT_G7 ((5474 * 2078 - 7599 - 1) / 2091) cert_G7_d2078_10 E_G7_d2078_10 [] = true := by
  decide +kernel

end IndexCert.Levels
