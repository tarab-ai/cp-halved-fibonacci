import IndexDefs

/-! Level G3: the differences [1, 4, 17] and the ratio 7/18.  The certificates show that
there is no node of depth 7, and that every node of depth `n < 7` has
`18 n ≤ 7 x n + 6` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_G3 : List Nat := [1, 4, 17]
def SLs_G3 : List (Nat × Nat × Nat) := [(2, 1, 0), (5, 2, 1)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_G3 : Nat := 0x110000f0000c0000a00007000050000200000
theorem lot_G3 : lotOK LOT_G3 SLs_G3 7 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_G3 : Nat := 0x20012
theorem dm_G3 : DM_G3 = mask D_G3 := by decide +kernel
theorem w_G3 : widthOK 18 7 7 LOT_G3 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_G3 : List Nat := []
theorem psi_G3 : (List.range 7).all
    (fun n => decide (18 * n ≤ 7 * lo SLs_G3 n + 6) || exc_G3.contains n) = true := by
  decide +kernel

end IndexCert.Levels
