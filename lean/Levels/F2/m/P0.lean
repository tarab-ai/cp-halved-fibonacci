import Levels.F2.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_F2_m_0 : List Nat := [
  8388608, 8650756, 10]

theorem go_F2_m : go DM_F2 5 1 2 LOT_F2 (hi 5 1 2) cert_F2_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
