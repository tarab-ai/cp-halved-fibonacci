import IndexDefs

/-! Level F1: the differences [1, 2, 3] and the ratio 1/4.  The certificates show that
there is no node of depth 1, and that every node of depth `n < 1` has
`4 n ≤ 1 x n + 0` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_F1 : List Nat := [1, 2, 3]
def SLs_F1 : List (Nat × Nat × Nat) := []
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_F1 : Nat := 0x100000
theorem lot_F1 : lotOK LOT_F1 SLs_F1 1 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_F1 : Nat := 0xe
theorem dm_F1 : DM_F1 = mask D_F1 := by decide +kernel
theorem w_F1 : widthOK 4 1 1 LOT_F1 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_F1 : List Nat := []
theorem psi_F1 : (List.range 1).all
    (fun n => decide (4 * n ≤ 1 * lo SLs_F1 n + 0) || exc_F1.contains n) = true := by
  decide +kernel

end IndexCert.Levels
