import Levels.G1.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G1_m_0 : List Nat := [
  4194304, 6]

theorem go_G1_m : go DM_G1 2 1 1 LOT_G1 (hi 2 1 1) cert_G1_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
