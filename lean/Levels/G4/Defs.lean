import IndexDefs

/-! Level G4: the differences [1, 4, 17, 72] and the ratio 28/73.  The certificates show that
there is no node of depth 28, and that every node of depth `n < 28` has
`73 n ≤ 28 x n + 50` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_G4 : List Nat := [1, 4, 17, 72]
def SLs_G4 : List (Nat × Nat × Nat) := [(2, 1, 0), (5, 2, 1), (18, 7, 6)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_G4 : Nat := 0x480004500042000400003d0003b000380003600033000300002e0002b000290002600024000210001e0001c000190001700014000120000f0000c0000a00007000050000200000
theorem lot_G4 : lotOK LOT_G4 SLs_G4 28 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_G4 : Nat := 0x1000000000000020012
theorem dm_G4 : DM_G4 = mask D_G4 := by decide +kernel
theorem w_G4 : widthOK 73 28 28 LOT_G4 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_G4 : List Nat := []
theorem psi_G4 : (List.range 28).all
    (fun n => decide (73 * n ≤ 28 * lo SLs_G4 n + 50) || exc_G4.contains n) = true := by
  decide +kernel

end IndexCert.Levels
