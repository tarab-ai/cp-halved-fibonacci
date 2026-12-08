import IndexCert
import Levels.F1.m.P0

/-! Level F1: from the certificates to the bounded-excess theorem `sl_F1`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F1 : ∀ t ∈ SLs_F1, SL D_F1 t.1 t.2.1 t.2.2 := by simp [SLs_F1]

theorem setup_F1 : Setup D_F1 4 1 1 SLs_F1 DM_F1 LOT_F1 :=
  ⟨dm_F1 ▸ tb_mask' D_F1, lot_eq lot_F1, by norm_num, hSL_F1, by decide, w_F1⟩

theorem nonode_F1 : ∀ x, ¬ Node D_F1 4 1 x 1 := by
  have v0 := valid_zero D_F1 4 1 1 LOT_F1 (hi 4 1 1)
  exact no_node_of_valid_hi setup_F1 _ go_F1_m v0

theorem excAll_F1 : ∀ n ∈ exc_F1, ∀ x, Node D_F1 4 1 x n → x n ≤ (4 * n - 0 - 1) / 1 → False := by
  simp [exc_F1]

/-- Bounded excess for level F1: `4 (b - a) ≤ 1 (s b - s a) + 0`. -/
theorem sl_F1 : SL D_F1 4 1 0 :=
  sl_level_exc (by norm_num) hSL_F1 (by decide) nonode_F1 exc_F1 excAll_F1 psi_F1

end IndexCert.Levels
