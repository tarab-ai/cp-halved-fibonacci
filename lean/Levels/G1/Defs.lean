import IndexDefs

/-! Level G1: the differences [1] and the ratio 1/2.  The certificates show that
there is no node of depth 1, and that every node of depth `n < 1` has
`2 n ≤ 1 x n + 0` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_G1 : List Nat := [1]
def SLs_G1 : List (Nat × Nat × Nat) := []
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_G1 : Nat := 0x100000
theorem lot_G1 : lotOK LOT_G1 SLs_G1 1 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_G1 : Nat := 0x2
theorem dm_G1 : DM_G1 = mask D_G1 := by decide +kernel
theorem w_G1 : widthOK 2 1 1 LOT_G1 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_G1 : List Nat := []
theorem psi_G1 : (List.range 1).all
    (fun n => decide (2 * n ≤ 1 * lo SLs_G1 n + 0) || exc_G1.contains n) = true := by
  decide +kernel

end IndexCert.Levels
