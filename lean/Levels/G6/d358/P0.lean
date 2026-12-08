import Levels.G6.d358.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G6_d358_0 : List Nat := [
  507510800, 998244836, 1488978872, 1493173644, 1497630104, 1497892248, 1493435800, 1493697940, 1426]

theorem go_G6_d358 : go DM_G6 1293 494 358 LOT_G6 ((1293 * 358 - 1490 - 1) / 494) cert_G6_d358_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
