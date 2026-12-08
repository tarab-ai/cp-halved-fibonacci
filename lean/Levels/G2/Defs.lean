import IndexDefs

/-! Level G2: the differences [1, 4] and the ratio 2/5.  The certificates show that
there is no node of depth 2, and that every node of depth `n < 2` has
`5 n ≤ 2 x n + 1` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_G2 : List Nat := [1, 4]
def SLs_G2 : List (Nat × Nat × Nat) := [(2, 1, 0)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_G2 : Nat := 0x40000200000
theorem lot_G2 : lotOK LOT_G2 SLs_G2 2 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_G2 : Nat := 0x12
theorem dm_G2 : DM_G2 = mask D_G2 := by decide +kernel
theorem w_G2 : widthOK 5 2 2 LOT_G2 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_G2 : List Nat := []
theorem psi_G2 : (List.range 2).all
    (fun n => decide (5 * n ≤ 2 * lo SLs_G2 n + 1) || exc_G2.contains n) = true := by
  decide +kernel

end IndexCert.Levels
