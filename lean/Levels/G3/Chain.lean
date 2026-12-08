import IndexCert
import Levels.G2.Chain
import Levels.G3.m.P0

/-! Level G3: from the certificates to the bounded-excess theorem `sl_G3`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G3 : ∀ t ∈ SLs_G3, SL D_G3 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact SL.subset (by decide) sl_G1
  · exact SL.subset (by decide) sl_G2

theorem setup_G3 : Setup D_G3 18 7 7 SLs_G3 DM_G3 LOT_G3 :=
  ⟨dm_G3 ▸ tb_mask' D_G3, lot_eq lot_G3, by norm_num, hSL_G3, by decide, w_G3⟩

theorem nonode_G3 : ∀ x, ¬ Node D_G3 18 7 x 7 := by
  have v0 := valid_zero D_G3 18 7 7 LOT_G3 (hi 18 7 7)
  exact no_node_of_valid_hi setup_G3 _ go_G3_m v0

theorem excAll_G3 : ∀ n ∈ exc_G3, ∀ x, Node D_G3 18 7 x n → x n ≤ (18 * n - 6 - 1) / 7 → False := by
  simp [exc_G3]

/-- Bounded excess for level G3: `18 (b - a) ≤ 7 (s b - s a) + 6`. -/
theorem sl_G3 : SL D_G3 18 7 6 :=
  sl_level_exc (by norm_num) hSL_G3 (by decide) nonode_G3 exc_G3 excAll_G3 psi_G3

end IndexCert.Levels
