import IndexDefs

/-! Level F4: the differences [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] and the ratio 14/73.  The certificates show that
there is no node of depth 28, and that every node of depth `n < 28` has
`73 n ≤ 14 x n + 53` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_F4 : List Nat := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]
def SLs_F4 : List (Nat × Nat × Nat) := [(4, 1, 0), (5, 1, 1), (36, 7, 13)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_F4 : Nat := 0x8f00089000840007f0007a00075000700006b00065000600005b00056000510004c00047000410003c00037000320002d00028000230001d00018000130000e000090000400000
theorem lot_F4 : lotOK LOT_F4 SLs_F4 28 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_F4 : Nat := 0x100000000000002000000008000040020212e
theorem dm_F4 : DM_F4 = mask D_F4 := by decide +kernel
theorem w_F4 : widthOK 73 14 28 LOT_F4 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_F4 : List Nat := []
theorem psi_F4 : (List.range 28).all
    (fun n => decide (73 * n ≤ 14 * lo SLs_F4 n + 53) || exc_F4.contains n) = true := by
  decide +kernel

end IndexCert.Levels
