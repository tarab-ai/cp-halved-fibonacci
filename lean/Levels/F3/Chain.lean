import IndexCert
import Levels.F2.Chain
import Levels.F3.m.P0

/-! Level F3: from the certificates to the bounded-excess theorem `sl_F3`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F3 : ∀ t ∈ SLs_F3, SL D_F3 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact SL.subset (by decide) sl_F1
  · exact SL.subset (by decide) sl_F2

theorem setup_F3 : Setup D_F3 36 7 7 SLs_F3 DM_F3 LOT_F3 :=
  ⟨dm_F3 ▸ tb_mask' D_F3, lot_eq lot_F3, by norm_num, hSL_F3, by decide, w_F3⟩

theorem nonode_F3 : ∀ x, ¬ Node D_F3 36 7 x 7 := by
  have v0 := valid_zero D_F3 36 7 7 LOT_F3 (hi 36 7 7)
  exact no_node_of_valid_hi setup_F3 _ go_F3_m v0

theorem excAll_F3 : ∀ n ∈ exc_F3, ∀ x, Node D_F3 36 7 x n → x n ≤ (36 * n - 13 - 1) / 7 → False := by
  simp [exc_F3]

/-- Bounded excess for level F3: `36 (b - a) ≤ 7 (s b - s a) + 13`. -/
theorem sl_F3 : SL D_F3 36 7 13 :=
  sl_level_exc (by norm_num) hSL_F3 (by decide) nonode_F3 exc_F3 excAll_F3 psi_F3

end IndexCert.Levels
