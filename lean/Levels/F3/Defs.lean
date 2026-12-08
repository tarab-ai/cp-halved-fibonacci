import IndexDefs

/-! Level F3: the differences [1, 2, 3, 5, 8, 13, 21, 34] and the ratio 7/36.  The certificates show that
there is no node of depth 7, and that every node of depth `n < 7` has
`36 n ≤ 7 x n + 13` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_F3 : List Nat := [1, 2, 3, 5, 8, 13, 21, 34]
def SLs_F3 : List (Nat × Nat × Nat) := [(4, 1, 0), (5, 1, 1)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_F3 : Nat := 0x220001d00018000130000e000090000400000
theorem lot_F3 : lotOK LOT_F3 SLs_F3 7 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_F3 : Nat := 0x40020212e
theorem dm_F3 : DM_F3 = mask D_F3 := by decide +kernel
theorem w_F3 : widthOK 36 7 7 LOT_F3 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_F3 : List Nat := []
theorem psi_F3 : (List.range 7).all
    (fun n => decide (36 * n ≤ 7 * lo SLs_F3 n + 13) || exc_F3.contains n) = true := by
  decide +kernel

end IndexCert.Levels
