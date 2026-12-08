import IndexDefs

/-! Level G5: the differences [1, 4, 17, 72, 305] and the ratio 117/306.  The certificates show that
there is no node of depth 118, and that every node of depth `n < 118` has
`306 n ≤ 117 x n + 279` (7 depths need their own certificate). -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_G5 : List Nat := [1, 4, 17, 72, 305]
def SLs_G5 : List (Nat × Nat × Nat) := [(2, 1, 0), (5, 2, 1), (18, 7, 6), (73, 28, 50)]
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_G5 : Nat := 0x132001300012d0012b001280012500123001200011d0011b001180011600113001100010e0010b00109001060010300101000fe000fc000f9000f6000f4000f1000ef000ec000e9000e7000e4000e2000df000dc000da000d7000d4000d2000cf000cd000ca000c7000c5000c2000c0000bd000ba000b8000b5000b3000b0000ad000ab000a8000a6000a3000a00009e0009b000990009600093000910008e0008b000890008600084000810007e0007c000790007700074000710006f0006c0006a0006700064000620005f0005d0005a000570005500052000500004d0004a000480004500042000400003d0003b000380003600033000300002e0002b000290002600024000210001e0001c000190001700014000120000f0000c0000a00007000050000200000
theorem lot_G5 : lotOK LOT_G5 SLs_G5 118 = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_G5 : Nat := 0x20000000000000000000000000000000000000000000000000000000001000000000000020012
theorem dm_G5 : DM_G5 = mask D_G5 := by decide +kernel
theorem w_G5 : widthOK 306 117 118 LOT_G5 = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_G5 : List Nat := [82, 95, 100, 105, 108, 110, 113]
theorem psi_G5 : (List.range 118).all
    (fun n => decide (306 * n ≤ 117 * lo SLs_G5 n + 279) || exc_G5.contains n) = true := by
  decide +kernel

end IndexCert.Levels
