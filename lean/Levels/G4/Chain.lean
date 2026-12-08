import IndexCert
import Levels.G3.Chain
import Levels.G4.m.P0

/-! Level G4: from the certificates to the bounded-excess theorem `sl_G4`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G4 : ∀ t ∈ SLs_G4, SL D_G4 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact SL.subset (by decide) sl_G1
  · exact SL.subset (by decide) sl_G2
  · exact SL.subset (by decide) sl_G3

theorem setup_G4 : Setup D_G4 73 28 28 SLs_G4 DM_G4 LOT_G4 :=
  ⟨dm_G4 ▸ tb_mask' D_G4, lot_eq lot_G4, by norm_num, hSL_G4, by decide, w_G4⟩

theorem nonode_G4 : ∀ x, ¬ Node D_G4 73 28 x 28 := by
  have v0 := valid_zero D_G4 73 28 28 LOT_G4 (hi 73 28 28)
  exact no_node_of_valid_hi setup_G4 _ go_G4_m v0

theorem excAll_G4 : ∀ n ∈ exc_G4, ∀ x, Node D_G4 73 28 x n → x n ≤ (73 * n - 50 - 1) / 28 → False := by
  simp [exc_G4]

/-- Bounded excess for level G4: `73 (b - a) ≤ 28 (s b - s a) + 50`. -/
theorem sl_G4 : SL D_G4 73 28 50 :=
  sl_level_exc (by norm_num) hSL_G4 (by decide) nonode_G4 exc_G4 excAll_G4 psi_G4

end IndexCert.Levels
