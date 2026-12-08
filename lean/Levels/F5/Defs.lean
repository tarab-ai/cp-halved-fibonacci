import IndexDefs

/-! Level F5: the differences [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610] and the ratio 117/612.  The certificates show that
there is no node of depth 118, and that every node of depth `n < 118` has
`612 n ≤ 117 x n + 657` (0 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_F5 : List Nat := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610]
def SLs_F5 : List (Nat × Nat × Nat) := [(4, 1, 0), (5, 1, 1), (36, 7, 13), (73, 14, 53)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_F5 : Nat := 0x2640025f0025a002540024f0024a002450023f0023a00235002300022b00225002200021b00216002110020b0020600201001fc001f6001f1001ec001e7001e2001dc001d7001d2001cd001c8001c2001bd001b8001b3001ad001a8001a30019e00199001930018e00189001840017f00179001740016f0016a001640015f0015a00155001500014a00145001400013b00136001300012b00126001210011b00116001110010c0010700101000fc000f7000f2000ed000e7000e2000dd000d8000d2000cd000c8000c3000be000b8000b3000ae000a9000a40009e00099000940008f00089000840007f0007a00075000700006b00065000600005b00056000510004c00047000410003c00037000320002d00028000230001d00018000130000e000090000400000
theorem lot_F5 : lotOK LOT_F5 SLs_F5 118 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_F5 : Nat := 0x40000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000002000000000000000000000100000000000002000000008000040020212e
theorem dm_F5 : DM_F5 = mask D_F5 := by decide +kernel
theorem w_F5 : widthOK 612 117 118 LOT_F5 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_F5 : List Nat := []
theorem psi_F5 : (List.range 118).all
    (fun n => decide (612 * n ≤ 117 * lo SLs_F5 n + 657) || exc_F5.contains n) = true := by
  decide +kernel

end IndexCert.Levels
