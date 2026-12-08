import Levels.G5.d105.States

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def cert_G5_d105_0 : List Nat := [
  117440512, 234881136, 352321760, 327156048, 436470180, 323223972, 322961720, 319029664, 318767412, 306]

theorem go_G5_d105 : go DM_G5 306 117 105 LOT_G5 ((306 * 105 - 279 - 1) / 117) cert_G5_d105_0 0 [] = true := by
  decide +kernel

end IndexCert.Levels
