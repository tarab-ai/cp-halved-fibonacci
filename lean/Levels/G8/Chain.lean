import IndexCert
import Levels.G7.Chain
import Levels.G8.m.P0
import Levels.G8.m.P1
import Levels.G8.m.P2
import Levels.G8.m.P3
import Levels.G8.m.P4
import Levels.G8.m.P5
import Levels.G8.m.P6
import Levels.G8.m.P7
import Levels.G8.m.P8
import Levels.G8.m.P9
import Levels.G8.m.P10
import Levels.G8.m.P11
import Levels.G8.m.P12
import Levels.G8.m.P13
import Levels.G8.m.P14
import Levels.G8.m.P15
import Levels.G8.m.P16
import Levels.G8.m.P17
import Levels.G8.m.P18
import Levels.G8.m.P19
import Levels.G8.m.P20
import Levels.G8.m.P21
import Levels.G8.m.P22
import Levels.G8.m.P23
import Levels.G8.m.P24
import Levels.G8.m.P25
import Levels.G8.m.P26
import Levels.G8.m.P27
import Levels.G8.m.P28
import Levels.G8.m.P29
import Levels.G8.m.P30
import Levels.G8.m.P31
import Levels.G8.m.P32
import Levels.G8.m.P33
import Levels.G8.m.P34
import Levels.G8.m.P35
import Levels.G8.m.P36
import Levels.G8.m.P37
import Levels.G8.m.P38
import Levels.G8.m.P39
import Levels.G8.m.P40
import Levels.G8.m.P41
import Levels.G8.m.P42
import Levels.G8.m.P43
import Levels.G8.m.P44
import Levels.G8.m.P45
import Levels.G8.m.P46
import Levels.G8.m.P47
import Levels.G8.m.P48
import Levels.G8.m.P49
import Levels.G8.m.P50
import Levels.G8.m.P51
import Levels.G8.m.P52
import Levels.G8.m.P53
import Levels.G8.m.P54
import Levels.G8.m.P55
import Levels.G8.m.P56
import Levels.G8.m.P57
import Levels.G8.m.P58
import Levels.G8.m.P59
import Levels.G8.m.P60
import Levels.G8.m.P61
import Levels.G8.m.P62
import Levels.G8.m.P63

/-! Level G8: from the certificates to the bounded-excess theorem `sl_G8`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G8 : ∀ t ∈ SLs_G8, SL D_G8 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G8, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_G1
  · exact SL.subset (by decide) sl_G2
  · exact SL.subset (by decide) sl_G3
  · exact SL.subset (by decide) sl_G4
  · exact SL.subset (by decide) sl_G5
  · exact SL.subset (by decide) sl_G6
  · exact SL.subset (by decide) sl_G7

theorem setup_G8 : Setup D_G8 23185 8856 8857 SLs_G8 DM_G8 LOT_G8 :=
  ⟨dm_G8 ▸ tb_mask' D_G8, lot_eq lot_G8, by norm_num, hSL_G8, by decide, w_G8⟩

theorem nonode_G8 : ∀ x, ¬ Node D_G8 23185 8856 x 8857 := by
  have v0 := valid_zero D_G8 23185 8856 8857 LOT_G8 (hi 23185 8856 8857)
  have v1 := valid_run setup_G8 _ run_G8_m_0 v0
  have v2 := valid_run setup_G8 _ run_G8_m_1 v1
  have v3 := valid_run setup_G8 _ run_G8_m_2 v2
  have v4 := valid_run setup_G8 _ run_G8_m_3 v3
  have v5 := valid_run setup_G8 _ run_G8_m_4 v4
  have v6 := valid_run setup_G8 _ run_G8_m_5 v5
  have v7 := valid_run setup_G8 _ run_G8_m_6 v6
  have v8 := valid_run setup_G8 _ run_G8_m_7 v7
  have v9 := valid_run setup_G8 _ run_G8_m_8 v8
  have v10 := valid_run setup_G8 _ run_G8_m_9 v9
  have v11 := valid_run setup_G8 _ run_G8_m_10 v10
  have v12 := valid_run setup_G8 _ run_G8_m_11 v11
  have v13 := valid_run setup_G8 _ run_G8_m_12 v12
  have v14 := valid_run setup_G8 _ run_G8_m_13 v13
  have v15 := valid_run setup_G8 _ run_G8_m_14 v14
  have v16 := valid_run setup_G8 _ run_G8_m_15 v15
  have v17 := valid_run setup_G8 _ run_G8_m_16 v16
  have v18 := valid_run setup_G8 _ run_G8_m_17 v17
  have v19 := valid_run setup_G8 _ run_G8_m_18 v18
  have v20 := valid_run setup_G8 _ run_G8_m_19 v19
  have v21 := valid_run setup_G8 _ run_G8_m_20 v20
  have v22 := valid_run setup_G8 _ run_G8_m_21 v21
  have v23 := valid_run setup_G8 _ run_G8_m_22 v22
  have v24 := valid_run setup_G8 _ run_G8_m_23 v23
  have v25 := valid_run setup_G8 _ run_G8_m_24 v24
  have v26 := valid_run setup_G8 _ run_G8_m_25 v25
  have v27 := valid_run setup_G8 _ run_G8_m_26 v26
  have v28 := valid_run setup_G8 _ run_G8_m_27 v27
  have v29 := valid_run setup_G8 _ run_G8_m_28 v28
  have v30 := valid_run setup_G8 _ run_G8_m_29 v29
  have v31 := valid_run setup_G8 _ run_G8_m_30 v30
  have v32 := valid_run setup_G8 _ run_G8_m_31 v31
  have v33 := valid_run setup_G8 _ run_G8_m_32 v32
  have v34 := valid_run setup_G8 _ run_G8_m_33 v33
  have v35 := valid_run setup_G8 _ run_G8_m_34 v34
  have v36 := valid_run setup_G8 _ run_G8_m_35 v35
  have v37 := valid_run setup_G8 _ run_G8_m_36 v36
  have v38 := valid_run setup_G8 _ run_G8_m_37 v37
  have v39 := valid_run setup_G8 _ run_G8_m_38 v38
  have v40 := valid_run setup_G8 _ run_G8_m_39 v39
  have v41 := valid_run setup_G8 _ run_G8_m_40 v40
  have v42 := valid_run setup_G8 _ run_G8_m_41 v41
  have v43 := valid_run setup_G8 _ run_G8_m_42 v42
  have v44 := valid_run setup_G8 _ run_G8_m_43 v43
  have v45 := valid_run setup_G8 _ run_G8_m_44 v44
  have v46 := valid_run setup_G8 _ run_G8_m_45 v45
  have v47 := valid_run setup_G8 _ run_G8_m_46 v46
  have v48 := valid_run setup_G8 _ run_G8_m_47 v47
  have v49 := valid_run setup_G8 _ run_G8_m_48 v48
  have v50 := valid_run setup_G8 _ run_G8_m_49 v49
  have v51 := valid_run setup_G8 _ run_G8_m_50 v50
  have v52 := valid_run setup_G8 _ run_G8_m_51 v51
  have v53 := valid_run setup_G8 _ run_G8_m_52 v52
  have v54 := valid_run setup_G8 _ run_G8_m_53 v53
  have v55 := valid_run setup_G8 _ run_G8_m_54 v54
  have v56 := valid_run setup_G8 _ run_G8_m_55 v55
  have v57 := valid_run setup_G8 _ run_G8_m_56 v56
  have v58 := valid_run setup_G8 _ run_G8_m_57 v57
  have v59 := valid_run setup_G8 _ run_G8_m_58 v58
  have v60 := valid_run setup_G8 _ run_G8_m_59 v59
  have v61 := valid_run setup_G8 _ run_G8_m_60 v60
  have v62 := valid_run setup_G8 _ run_G8_m_61 v61
  have v63 := valid_run setup_G8 _ run_G8_m_62 v62
  exact no_node_of_valid_hi setup_G8 _ go_G8_m v63

theorem excAll_G8 : ∀ n ∈ exc_G8, ∀ x, Node D_G8 23185 8856 x n → x n ≤ (23185 * n - 40986 - 1) / 8856 → False := by
  simp [exc_G8]

/-- Bounded excess for level G8: `23185 (b - a) ≤ 8856 (s b - s a) + 40986`. -/
theorem sl_G8 : SL D_G8 23185 8856 40986 :=
  sl_level_exc (by norm_num) hSL_G8 (by decide) nonode_G8 exc_G8 excAll_G8 psi_G8

end IndexCert.Levels
