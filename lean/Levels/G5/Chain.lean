import IndexCert
import Levels.G4.Chain
import Levels.G5.m.P0
import Levels.G5.d82.P0
import Levels.G5.d95.P0
import Levels.G5.d100.P0
import Levels.G5.d105.P0
import Levels.G5.d108.P0
import Levels.G5.d110.P0
import Levels.G5.d113.P0

/-! Level G5: from the certificates to the bounded-excess theorem `sl_G5`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G5 : ∀ t ∈ SLs_G5, SL D_G5 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G5, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_G1
  · exact SL.subset (by decide) sl_G2
  · exact SL.subset (by decide) sl_G3
  · exact SL.subset (by decide) sl_G4

theorem setup_G5 : Setup D_G5 306 117 118 SLs_G5 DM_G5 LOT_G5 :=
  ⟨dm_G5 ▸ tb_mask' D_G5, lot_eq lot_G5, by norm_num, hSL_G5, by decide, w_G5⟩

theorem nonode_G5 : ∀ x, ¬ Node D_G5 306 117 x 118 := by
  have v0 := valid_zero D_G5 306 117 118 LOT_G5 (hi 306 117 118)
  exact no_node_of_valid_hi setup_G5 _ go_G5_m v0

theorem exc_G5_82 : ∀ x, Node D_G5 306 117 x 82 → x 82 ≤ (306 * 82 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 82 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 82 LOT_G5 ((306 * 82 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d82 v0

theorem exc_G5_95 : ∀ x, Node D_G5 306 117 x 95 → x 95 ≤ (306 * 95 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 95 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 95 LOT_G5 ((306 * 95 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d95 v0

theorem exc_G5_100 : ∀ x, Node D_G5 306 117 x 100 → x 100 ≤ (306 * 100 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 100 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 100 LOT_G5 ((306 * 100 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d100 v0

theorem exc_G5_105 : ∀ x, Node D_G5 306 117 x 105 → x 105 ≤ (306 * 105 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 105 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 105 LOT_G5 ((306 * 105 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d105 v0

theorem exc_G5_108 : ∀ x, Node D_G5 306 117 x 108 → x 108 ≤ (306 * 108 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 108 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 108 LOT_G5 ((306 * 108 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d108 v0

theorem exc_G5_110 : ∀ x, Node D_G5 306 117 x 110 → x 110 ≤ (306 * 110 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 110 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 110 LOT_G5 ((306 * 110 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d110 v0

theorem exc_G5_113 : ∀ x, Node D_G5 306 117 x 113 → x 113 ≤ (306 * 113 - 279 - 1) / 117 → False := by
  have S := setup_G5.mono (show 113 ≤ 118 by norm_num)
  have v0 := valid_zero D_G5 306 117 113 LOT_G5 ((306 * 113 - 279 - 1) / 117)
  exact no_node_of_valid S _ go_G5_d113 v0

theorem excAll_G5 : ∀ n ∈ exc_G5, ∀ x, Node D_G5 306 117 x n → x n ≤ (306 * n - 279 - 1) / 117 → False := by
  intro n hn
  simp only [exc_G5, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exc_G5_82
  · exact exc_G5_95
  · exact exc_G5_100
  · exact exc_G5_105
  · exact exc_G5_108
  · exact exc_G5_110
  · exact exc_G5_113

/-- Bounded excess for level G5: `306 (b - a) ≤ 117 (s b - s a) + 279`. -/
theorem sl_G5 : SL D_G5 306 117 279 :=
  sl_level_exc (by norm_num) hSL_G5 (by decide) nonode_G5 exc_G5 excAll_G5 psi_G5

end IndexCert.Levels
