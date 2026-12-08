import Levels.G6.d384.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G6_d384_0 : List Nat := [
  125829128, 616562808, 1107296844, 1598030880, 1602225652, 1606682112, 1606944256, 1602487808, 1602749948, 1530]

theorem go_G6_d384 : go DM_G6 1293 494 384 LOT_G6 ((1293 * 384 - 1490 - 1) / 494) cert_G6_d384_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
