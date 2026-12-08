import IndexCert
import Levels.G1.m.P0

/-! Level G1: from the certificates to the bounded-excess theorem `sl_G1`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G1 : ∀ t ∈ SLs_G1, SL D_G1 t.1 t.2.1 t.2.2 := by simp [SLs_G1]

theorem setup_G1 : Setup D_G1 2 1 1 SLs_G1 DM_G1 LOT_G1 :=
  ⟨dm_G1 ▸ tb_mask' D_G1, lot_eq lot_G1, by norm_num, hSL_G1, by decide, w_G1⟩

theorem nonode_G1 : ∀ x, ¬ Node D_G1 2 1 x 1 := by
  have v0 := valid_zero D_G1 2 1 1 LOT_G1 (hi 2 1 1)
  exact no_node_of_valid_hi setup_G1 _ go_G1_m v0

theorem excAll_G1 : ∀ n ∈ exc_G1, ∀ x, Node D_G1 2 1 x n → x n ≤ (2 * n - 0 - 1) / 1 → False := by
  simp [exc_G1]

/-- Bounded excess for level G1: `2 (b - a) ≤ 1 (s b - s a) + 0`. -/
theorem sl_G1 : SL D_G1 2 1 0 :=
  sl_level_exc (by norm_num) hSL_G1 (by decide) nonode_G1 exc_G1 excAll_G1 psi_G1

end IndexCert.Levels
