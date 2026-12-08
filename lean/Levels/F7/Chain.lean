import IndexCert
import Levels.F6.Chain
import Levels.F7.m.P0
import Levels.F7.m.P1
import Levels.F7.m.P2
import Levels.F7.m.P3
import Levels.F7.m.P4
import Levels.F7.m.P5
import Levels.F7.m.P6
import Levels.F7.m.P7
import Levels.F7.m.P8
import Levels.F7.m.P9
import Levels.F7.m.P10
import Levels.F7.m.P11
import Levels.F7.m.P12
import Levels.F7.m.P13
import Levels.F7.m.P14
import Levels.F7.m.P15
import Levels.F7.m.P16
import Levels.F7.m.P17
import Levels.F7.m.P18
import Levels.F7.m.P19
import Levels.F7.m.P20
import Levels.F7.m.P21
import Levels.F7.m.P22
import Levels.F7.m.P23
import Levels.F7.m.P24
import Levels.F7.m.P25
import Levels.F7.m.P26
import Levels.F7.m.P27
import Levels.F7.m.P28
import Levels.F7.m.P29
import Levels.F7.m.P30
import Levels.F7.m.P31
import Levels.F7.m.P32
import Levels.F7.m.P33
import Levels.F7.m.P34
import Levels.F7.m.P35

/-! Level F7: from the certificates to the bounded-excess theorem `sl_F7`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_F7 : ∀ t ∈ SLs_F7, SL D_F7 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_F7, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_F1
  · exact SL.subset (by decide) sl_F2
  · exact SL.subset (by decide) sl_F3
  · exact SL.subset (by decide) sl_F4
  · exact SL.subset (by decide) sl_F5
  · exact SL.subset (by decide) sl_F6

theorem setup_F7 : Setup D_F7 10948 2091 2093 SLs_F7 DM_F7 LOT_F7 :=
  ⟨dm_F7 ▸ tb_mask' D_F7, lot_eq lot_F7, by norm_num, hSL_F7, by decide, w_F7⟩

theorem nonode_F7 : ∀ x, ¬ Node D_F7 10948 2091 x 2093 := by
  have v0 := valid_zero D_F7 10948 2091 2093 LOT_F7 (hi 10948 2091 2093)
  have v1 := valid_run setup_F7 _ run_F7_m_0 v0
  have v2 := valid_run setup_F7 _ run_F7_m_1 v1
  have v3 := valid_run setup_F7 _ run_F7_m_2 v2
  have v4 := valid_run setup_F7 _ run_F7_m_3 v3
  have v5 := valid_run setup_F7 _ run_F7_m_4 v4
  have v6 := valid_run setup_F7 _ run_F7_m_5 v5
  have v7 := valid_run setup_F7 _ run_F7_m_6 v6
  have v8 := valid_run setup_F7 _ run_F7_m_7 v7
  have v9 := valid_run setup_F7 _ run_F7_m_8 v8
  have v10 := valid_run setup_F7 _ run_F7_m_9 v9
  have v11 := valid_run setup_F7 _ run_F7_m_10 v10
  have v12 := valid_run setup_F7 _ run_F7_m_11 v11
  have v13 := valid_run setup_F7 _ run_F7_m_12 v12
  have v14 := valid_run setup_F7 _ run_F7_m_13 v13
  have v15 := valid_run setup_F7 _ run_F7_m_14 v14
  have v16 := valid_run setup_F7 _ run_F7_m_15 v15
  have v17 := valid_run setup_F7 _ run_F7_m_16 v16
  have v18 := valid_run setup_F7 _ run_F7_m_17 v17
  have v19 := valid_run setup_F7 _ run_F7_m_18 v18
  have v20 := valid_run setup_F7 _ run_F7_m_19 v19
  have v21 := valid_run setup_F7 _ run_F7_m_20 v20
  have v22 := valid_run setup_F7 _ run_F7_m_21 v21
  have v23 := valid_run setup_F7 _ run_F7_m_22 v22
  have v24 := valid_run setup_F7 _ run_F7_m_23 v23
  have v25 := valid_run setup_F7 _ run_F7_m_24 v24
  have v26 := valid_run setup_F7 _ run_F7_m_25 v25
  have v27 := valid_run setup_F7 _ run_F7_m_26 v26
  have v28 := valid_run setup_F7 _ run_F7_m_27 v27
  have v29 := valid_run setup_F7 _ run_F7_m_28 v28
  have v30 := valid_run setup_F7 _ run_F7_m_29 v29
  have v31 := valid_run setup_F7 _ run_F7_m_30 v30
  have v32 := valid_run setup_F7 _ run_F7_m_31 v31
  have v33 := valid_run setup_F7 _ run_F7_m_32 v32
  have v34 := valid_run setup_F7 _ run_F7_m_33 v33
  have v35 := valid_run setup_F7 _ run_F7_m_34 v34
  exact no_node_of_valid_hi setup_F7 _ go_F7_m v35

theorem excAll_F7 : ∀ n ∈ exc_F7, ∀ x, Node D_F7 10948 2091 x n → x n ≤ (10948 * n - 19924 - 1) / 2091 → False := by
  simp [exc_F7]

/-- Bounded excess for level F7: `10948 (b - a) ≤ 2091 (s b - s a) + 19924`. -/
theorem sl_F7 : SL D_F7 10948 2091 19924 :=
  sl_level_exc (by norm_num) hSL_F7 (by decide) nonode_F7 exc_F7 excAll_F7 psi_F7

end IndexCert.Levels
