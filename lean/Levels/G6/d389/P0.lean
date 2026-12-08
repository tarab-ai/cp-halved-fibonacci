import Levels.G6.d389.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G6_d389_0 : List Nat := [
  125829128, 616562808, 1107296844, 1598030880, 1602225652, 1627653652, 1627915796, 1602487828, 1623459348, 1623721488, 1619265040, 1606419960, 1610876408, 1619527180, 1615070732, 1615332872,
  1610614268, 1614808576, 1542]

theorem go_G6_d389 : go DM_G6 1293 494 389 LOT_G6 ((1293 * 389 - 1490 - 1) / 494) cert_G6_d389_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
