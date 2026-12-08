import Levels.F4.m.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_F4_m_0 : List Nat := [
  4456448, 46137344, 117702656, 8388612, 21233668, 76021764, 12845064, 25690120, 54525960, 16777228, 29360140, 33816592, 25165844, 96993304, 46661660, 75497500,
  37748768, 105381920, 55050276, 117964844, 58720308, 104857656, 92536904, 96469080, 113770588, 109314148, 113246312, 117440620, 114]

theorem go_F4_m : go DM_F4 73 14 28 LOT_F4 (hi 73 14 28) cert_F4_m_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
