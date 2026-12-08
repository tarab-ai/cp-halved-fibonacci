import Levels.F3.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_F3_m_0 : List Nat := [
  4456448, 29360128, 8388612, 12845064, 29622284, 30]

theorem go_F3_m : go DM_F3 36 7 7 LOT_F3 (hi 36 7 7) cert_F3_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
