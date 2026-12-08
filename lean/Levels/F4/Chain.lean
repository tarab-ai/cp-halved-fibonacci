import IndexCert
import Levels.F3.Chain
import Levels.F4.m.P0

/-! Level F4: from the certificates to the bounded-excess theorem `sl_F4`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F4 : ∀ t ∈ SLs_F4, SL D_F4 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact SL.subset (by decide) sl_F1
  · exact SL.subset (by decide) sl_F2
  · exact SL.subset (by decide) sl_F3

theorem setup_F4 : Setup D_F4 73 14 28 SLs_F4 DM_F4 LOT_F4 :=
  ⟨dm_F4 ▸ tb_mask' D_F4, lot_eq lot_F4, by norm_num, hSL_F4, by decide, w_F4⟩

theorem nonode_F4 : ∀ x, ¬ Node D_F4 73 14 x 28 := by
  have v0 := valid_zero D_F4 73 14 28 LOT_F4 (hi 73 14 28)
  exact no_node_of_valid_hi setup_F4 _ go_F4_m v0

theorem excAll_F4 : ∀ n ∈ exc_F4, ∀ x, Node D_F4 73 14 x n → x n ≤ (73 * n - 53 - 1) / 14 → False := by
  simp [exc_F4]

/-- Bounded excess for level F4: `73 (b - a) ≤ 14 (s b - s a) + 53`. -/
theorem sl_F4 : SL D_F4 73 14 53 :=
  sl_level_exc (by norm_num) hSL_F4 (by decide) nonode_F4 exc_F4 excAll_F4 psi_F4

end IndexCert.Levels
