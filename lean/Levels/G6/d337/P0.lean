import Levels.G6.d337.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G6_d337_0 : List Nat := [
  528482340, 415236600, 1409549636, 1409811780, 1405355332, 1405617472, 1401161024, 1401423164, 1396966716, 1397228856, 910427448, 906233140, 906494820, 419693412, 415499104, 415760784,
  398]

theorem go_G6_d337 : go DM_G6 1293 494 337 LOT_G6 ((1293 * 337 - 1490 - 1) / 494) cert_G6_d337_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
