import IndexCert
import Levels.G1.Chain
import Levels.G2.m.P0

/-! Level G2: from the certificates to the bounded-excess theorem `sl_G2`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G2 : ∀ t ∈ SLs_G2, SL D_G2 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact SL.subset (by decide) sl_G1

theorem setup_G2 : Setup D_G2 5 2 2 SLs_G2 DM_G2 LOT_G2 :=
  ⟨dm_G2 ▸ tb_mask' D_G2, lot_eq lot_G2, by norm_num, hSL_G2, by decide, w_G2⟩

theorem nonode_G2 : ∀ x, ¬ Node D_G2 5 2 x 2 := by
  have v0 := valid_zero D_G2 5 2 2 LOT_G2 (hi 5 2 2)
  exact no_node_of_valid_hi setup_G2 _ go_G2_m v0

theorem excAll_G2 : ∀ n ∈ exc_G2, ∀ x, Node D_G2 5 2 x n → x n ≤ (5 * n - 1 - 1) / 2 → False := by
  simp [exc_G2]

/-- Bounded excess for level G2: `5 (b - a) ≤ 2 (s b - s a) + 1`. -/
theorem sl_G2 : SL D_G2 5 2 1 :=
  sl_level_exc (by norm_num) hSL_G2 (by decide) nonode_G2 exc_G2 excAll_G2 psi_G2

end IndexCert.Levels
