import Levels.G5.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_m_0 : List Nat := [
  490995712, 495190020, 146800668, 264241292, 381681916, 377487724, 495452628, 373555668, 377749976, 373293416, 358]

theorem go_G5_m : go DM_G5 306 117 118 LOT_G5 (hi 306 117 118) cert_G5_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
