import IndexDefs

/-! Level F2: the differences [1, 2, 3, 5, 8] and the ratio 1/5.  The certificates show that
there is no node of depth 2, and that every node of depth `n < 2` has
`5 n ≤ 1 x n + 1` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_F2 : List Nat := [1, 2, 3, 5, 8]
def SLs_F2 : List (Nat × Nat × Nat) := [(4, 1, 0)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_F2 : Nat := 0x80000400000
theorem lot_F2 : lotOK LOT_F2 SLs_F2 2 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_F2 : Nat := 0x12e
theorem dm_F2 : DM_F2 = mask D_F2 := by decide +kernel
theorem w_F2 : widthOK 5 1 2 LOT_F2 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_F2 : List Nat := []
theorem psi_F2 : (List.range 2).all
    (fun n => decide (5 * n ≤ 1 * lo SLs_F2 n + 1) || exc_F2.contains n) = true := by
  decide +kernel

end IndexCert.Levels
