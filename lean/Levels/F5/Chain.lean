import IndexCert
import Levels.F4.Chain
import Levels.F5.m.P0

/-! Level F5: from the certificates to the bounded-excess theorem `sl_F5`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F5 : ∀ t ∈ SLs_F5, SL D_F5 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F5, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_F1
  · exact SL.subset (by decide) sl_F2
  · exact SL.subset (by decide) sl_F3
  · exact SL.subset (by decide) sl_F4

theorem setup_F5 : Setup D_F5 612 117 118 SLs_F5 DM_F5 LOT_F5 :=
  ⟨dm_F5 ▸ tb_mask' D_F5, lot_eq lot_F5, by norm_num, hSL_F5, by decide, w_F5⟩

theorem nonode_F5 : ∀ x, ¬ Node D_F5 612 117 x 118 := by
  have v0 := valid_zero D_F5 612 117 118 LOT_F5 (hi 612 117 118)
  exact no_node_of_valid_hi setup_F5 _ go_F5_m v0

theorem excAll_F5 : ∀ n ∈ exc_F5, ∀ x, Node D_F5 612 117 x n → x n ≤ (612 * n - 657 - 1) / 117 → False := by
  simp [exc_F5]

/-- Bounded excess for level F5: `612 (b - a) ≤ 117 (s b - s a) + 657`. -/
theorem sl_F5 : SL D_F5 612 117 657 :=
  sl_level_exc (by norm_num) hSL_F5 (by decide) nonode_F5 exc_F5 excAll_F5 psi_F5

end IndexCert.Levels
