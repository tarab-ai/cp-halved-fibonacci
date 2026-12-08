import IndexCert
import Levels.F5.Chain
import Levels.F6.m.P0
import Levels.F6.m.P1
import Levels.F6.m.P2
import Levels.F6.m.P3
import Levels.F6.m.P4

/-! Level F6: from the certificates to the bounded-excess theorem `sl_F6`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F6 : ∀ t ∈ SLs_F6, SL D_F6 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F6, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_F1
  · exact SL.subset (by decide) sl_F2
  · exact SL.subset (by decide) sl_F3
  · exact SL.subset (by decide) sl_F4
  · exact SL.subset (by decide) sl_F5

theorem setup_F6 : Setup D_F6 2586 494 496 SLs_F6 DM_F6 LOT_F6 :=
  ⟨dm_F6 ▸ tb_mask' D_F6, lot_eq lot_F6, by norm_num, hSL_F6, by decide, w_F6⟩

theorem nonode_F6 : ∀ x, ¬ Node D_F6 2586 494 x 496 := by
  have v0 := valid_zero D_F6 2586 494 496 LOT_F6 (hi 2586 494 496)
  have v1 := valid_run setup_F6 _ run_F6_m_0 v0
  have v2 := valid_run setup_F6 _ run_F6_m_1 v1
  have v3 := valid_run setup_F6 _ run_F6_m_2 v2
  have v4 := valid_run setup_F6 _ run_F6_m_3 v3
  exact no_node_of_valid_hi setup_F6 _ go_F6_m v4

theorem excAll_F6 : ∀ n ∈ exc_F6, ∀ x, Node D_F6 2586 494 x n → x n ≤ (2586 * n - 3750 - 1) / 494 → False := by
  simp [exc_F6]

/-- Bounded excess for level F6: `2586 (b - a) ≤ 494 (s b - s a) + 3750`. -/
theorem sl_F6 : SL D_F6 2586 494 3750 :=
  sl_level_exc (by norm_num) hSL_F6 (by decide) nonode_F6 exc_F6 excAll_F6 psi_F6

end IndexCert.Levels
