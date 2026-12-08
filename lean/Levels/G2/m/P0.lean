import Levels.G2.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G2_m_0 : List Nat := [
  8388608, 10]

theorem go_G2_m : go DM_G2 5 2 2 LOT_G2 (hi 5 2 2) cert_G2_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
