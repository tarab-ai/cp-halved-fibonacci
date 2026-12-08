import Levels.G3.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G3_m_0 : List Nat := [
  29360128, 30]

theorem go_G3_m : go DM_G3 18 7 7 LOT_G3 (hi 18 7 7) cert_G3_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
