import Levels.G4.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G4_m_0 : List Nat := [
  117440512, 114]

theorem go_G4_m : go DM_G4 73 28 28 LOT_G4 (hi 73 28 28) cert_G4_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
