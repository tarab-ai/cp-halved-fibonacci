import IndexCert
import Levels.F1.Chain
import Levels.F2.m.P0

/-! Level F2: from the certificates to the bounded-excess theorem `sl_F2`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F2 : ∀ t ∈ SLs_F2, SL D_F2 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact SL.subset (by decide) sl_F1

theorem setup_F2 : Setup D_F2 5 1 2 SLs_F2 DM_F2 LOT_F2 :=
  ⟨dm_F2 ▸ tb_mask' D_F2, lot_eq lot_F2, by norm_num, hSL_F2, by decide, w_F2⟩

theorem nonode_F2 : ∀ x, ¬ Node D_F2 5 1 x 2 := by
  have v0 := valid_zero D_F2 5 1 2 LOT_F2 (hi 5 1 2)
  exact no_node_of_valid_hi setup_F2 _ go_F2_m v0

theorem excAll_F2 : ∀ n ∈ exc_F2, ∀ x, Node D_F2 5 1 x n → x n ≤ (5 * n - 1 - 1) / 1 → False := by
  simp [exc_F2]

/-- Bounded excess for level F2: `5 (b - a) ≤ 1 (s b - s a) + 1`. -/
theorem sl_F2 : SL D_F2 5 1 1 :=
  sl_level_exc (by norm_num) hSL_F2 (by decide) nonode_F2 exc_F2 excAll_F2 psi_F2

end IndexCert.Levels
