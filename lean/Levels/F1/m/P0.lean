import Levels.F1.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_F1_m_0 : List Nat := [
  4194304, 4456448, 4718592, 6]

theorem go_F1_m : go DM_F1 4 1 1 LOT_F1 (hi 4 1 1) cert_F1_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
