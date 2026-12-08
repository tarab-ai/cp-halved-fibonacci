import IndexCert
import Levels.G5.Chain
import Levels.G6.m.P0
import Levels.G6.m.P1
import Levels.G6.d324.P0
import Levels.G6.d337.P0
import Levels.G6.d350.P0
import Levels.G6.d358.P0
import Levels.G6.d363.P0
import Levels.G6.d371.P0
import Levels.G6.d376.P0
import Levels.G6.d384.P0
import Levels.G6.d389.P0
import Levels.G6.d392.P0
import Levels.G6.d397.P0
import Levels.G6.d402.P0
import Levels.G6.d405.P0
import Levels.G6.d410.P0
import Levels.G6.d415.P0
import Levels.G6.d418.P0
import Levels.G6.d423.P0
import Levels.G6.d428.P0
import Levels.G6.d431.P0
import Levels.G6.d436.P0
import Levels.G6.d439.P0
import Levels.G6.d441.P0
import Levels.G6.d444.P0
import Levels.G6.d449.P0
import Levels.G6.d452.P0
import Levels.G6.d454.P0
import Levels.G6.d457.P0
import Levels.G6.d457.P1
import Levels.G6.d462.P0
import Levels.G6.d462.P1
import Levels.G6.d465.P0
import Levels.G6.d465.P1
import Levels.G6.d467.P0
import Levels.G6.d470.P0
import Levels.G6.d470.P1
import Levels.G6.d473.P0
import Levels.G6.d473.P1
import Levels.G6.d475.P0
import Levels.G6.d478.P0
import Levels.G6.d480.P0
import Levels.G6.d483.P0
import Levels.G6.d486.P0
import Levels.G6.d488.P0
import Levels.G6.d491.P0
import Levels.G6.d493.P0

/-! Level G6: from the certificates to the bounded-excess theorem `sl_G6`. -/

namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hSL_G6 : ∀ t ∈ SLs_G6, SL D_G6 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [SLs_G6, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact SL.subset (by decide) sl_G1
  · exact SL.subset (by decide) sl_G2
  · exact SL.subset (by decide) sl_G3
  · exact SL.subset (by decide) sl_G4
  · exact SL.subset (by decide) sl_G5

theorem setup_G6 : Setup D_G6 1293 494 495 SLs_G6 DM_G6 LOT_G6 :=
  ⟨dm_G6 ▸ tb_mask' D_G6, lot_eq lot_G6, by norm_num, hSL_G6, by decide, w_G6⟩

theorem nonode_G6 : ∀ x, ¬ Node D_G6 1293 494 x 495 := by
  have v0 := valid_zero D_G6 1293 494 495 LOT_G6 (hi 1293 494 495)
  have v1 := valid_run setup_G6 _ run_G6_m_0 v0
  exact no_node_of_valid_hi setup_G6 _ go_G6_m v1

theorem exc_G6_324 : ∀ x, Node D_G6 1293 494 x 324 → x 324 ≤ (1293 * 324 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 324 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 324 LOT_G6 ((1293 * 324 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d324 v0

theorem exc_G6_337 : ∀ x, Node D_G6 1293 494 x 337 → x 337 ≤ (1293 * 337 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 337 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 337 LOT_G6 ((1293 * 337 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d337 v0

theorem exc_G6_350 : ∀ x, Node D_G6 1293 494 x 350 → x 350 ≤ (1293 * 350 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 350 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 350 LOT_G6 ((1293 * 350 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d350 v0

theorem exc_G6_358 : ∀ x, Node D_G6 1293 494 x 358 → x 358 ≤ (1293 * 358 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 358 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 358 LOT_G6 ((1293 * 358 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d358 v0

theorem exc_G6_363 : ∀ x, Node D_G6 1293 494 x 363 → x 363 ≤ (1293 * 363 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 363 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 363 LOT_G6 ((1293 * 363 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d363 v0

theorem exc_G6_371 : ∀ x, Node D_G6 1293 494 x 371 → x 371 ≤ (1293 * 371 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 371 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 371 LOT_G6 ((1293 * 371 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d371 v0

theorem exc_G6_376 : ∀ x, Node D_G6 1293 494 x 376 → x 376 ≤ (1293 * 376 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 376 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 376 LOT_G6 ((1293 * 376 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d376 v0

theorem exc_G6_384 : ∀ x, Node D_G6 1293 494 x 384 → x 384 ≤ (1293 * 384 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 384 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 384 LOT_G6 ((1293 * 384 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d384 v0

theorem exc_G6_389 : ∀ x, Node D_G6 1293 494 x 389 → x 389 ≤ (1293 * 389 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 389 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 389 LOT_G6 ((1293 * 389 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d389 v0

theorem exc_G6_392 : ∀ x, Node D_G6 1293 494 x 392 → x 392 ≤ (1293 * 392 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 392 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 392 LOT_G6 ((1293 * 392 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d392 v0

theorem exc_G6_397 : ∀ x, Node D_G6 1293 494 x 397 → x 397 ≤ (1293 * 397 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 397 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 397 LOT_G6 ((1293 * 397 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d397 v0

theorem exc_G6_402 : ∀ x, Node D_G6 1293 494 x 402 → x 402 ≤ (1293 * 402 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 402 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 402 LOT_G6 ((1293 * 402 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d402 v0

theorem exc_G6_405 : ∀ x, Node D_G6 1293 494 x 405 → x 405 ≤ (1293 * 405 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 405 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 405 LOT_G6 ((1293 * 405 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d405 v0

theorem exc_G6_410 : ∀ x, Node D_G6 1293 494 x 410 → x 410 ≤ (1293 * 410 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 410 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 410 LOT_G6 ((1293 * 410 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d410 v0

theorem exc_G6_415 : ∀ x, Node D_G6 1293 494 x 415 → x 415 ≤ (1293 * 415 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 415 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 415 LOT_G6 ((1293 * 415 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d415 v0

theorem exc_G6_418 : ∀ x, Node D_G6 1293 494 x 418 → x 418 ≤ (1293 * 418 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 418 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 418 LOT_G6 ((1293 * 418 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d418 v0

theorem exc_G6_423 : ∀ x, Node D_G6 1293 494 x 423 → x 423 ≤ (1293 * 423 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 423 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 423 LOT_G6 ((1293 * 423 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d423 v0

theorem exc_G6_428 : ∀ x, Node D_G6 1293 494 x 428 → x 428 ≤ (1293 * 428 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 428 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 428 LOT_G6 ((1293 * 428 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d428 v0

theorem exc_G6_431 : ∀ x, Node D_G6 1293 494 x 431 → x 431 ≤ (1293 * 431 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 431 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 431 LOT_G6 ((1293 * 431 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d431 v0

theorem exc_G6_436 : ∀ x, Node D_G6 1293 494 x 436 → x 436 ≤ (1293 * 436 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 436 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 436 LOT_G6 ((1293 * 436 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d436 v0

theorem exc_G6_439 : ∀ x, Node D_G6 1293 494 x 439 → x 439 ≤ (1293 * 439 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 439 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 439 LOT_G6 ((1293 * 439 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d439 v0

theorem exc_G6_441 : ∀ x, Node D_G6 1293 494 x 441 → x 441 ≤ (1293 * 441 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 441 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 441 LOT_G6 ((1293 * 441 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d441 v0

theorem exc_G6_444 : ∀ x, Node D_G6 1293 494 x 444 → x 444 ≤ (1293 * 444 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 444 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 444 LOT_G6 ((1293 * 444 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d444 v0

theorem exc_G6_449 : ∀ x, Node D_G6 1293 494 x 449 → x 449 ≤ (1293 * 449 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 449 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 449 LOT_G6 ((1293 * 449 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d449 v0

theorem exc_G6_452 : ∀ x, Node D_G6 1293 494 x 452 → x 452 ≤ (1293 * 452 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 452 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 452 LOT_G6 ((1293 * 452 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d452 v0

theorem exc_G6_454 : ∀ x, Node D_G6 1293 494 x 454 → x 454 ≤ (1293 * 454 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 454 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 454 LOT_G6 ((1293 * 454 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d454 v0

theorem exc_G6_457 : ∀ x, Node D_G6 1293 494 x 457 → x 457 ≤ (1293 * 457 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 457 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 457 LOT_G6 ((1293 * 457 - 1490 - 1) / 494)
  have v1 := valid_run S _ run_G6_d457_0 v0
  exact no_node_of_valid S _ go_G6_d457 v1

theorem exc_G6_462 : ∀ x, Node D_G6 1293 494 x 462 → x 462 ≤ (1293 * 462 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 462 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 462 LOT_G6 ((1293 * 462 - 1490 - 1) / 494)
  have v1 := valid_run S _ run_G6_d462_0 v0
  exact no_node_of_valid S _ go_G6_d462 v1

theorem exc_G6_465 : ∀ x, Node D_G6 1293 494 x 465 → x 465 ≤ (1293 * 465 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 465 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 465 LOT_G6 ((1293 * 465 - 1490 - 1) / 494)
  have v1 := valid_run S _ run_G6_d465_0 v0
  exact no_node_of_valid S _ go_G6_d465 v1

theorem exc_G6_467 : ∀ x, Node D_G6 1293 494 x 467 → x 467 ≤ (1293 * 467 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 467 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 467 LOT_G6 ((1293 * 467 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d467 v0

theorem exc_G6_470 : ∀ x, Node D_G6 1293 494 x 470 → x 470 ≤ (1293 * 470 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 470 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 470 LOT_G6 ((1293 * 470 - 1490 - 1) / 494)
  have v1 := valid_run S _ run_G6_d470_0 v0
  exact no_node_of_valid S _ go_G6_d470 v1

theorem exc_G6_473 : ∀ x, Node D_G6 1293 494 x 473 → x 473 ≤ (1293 * 473 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 473 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 473 LOT_G6 ((1293 * 473 - 1490 - 1) / 494)
  have v1 := valid_run S _ run_G6_d473_0 v0
  exact no_node_of_valid S _ go_G6_d473 v1

theorem exc_G6_475 : ∀ x, Node D_G6 1293 494 x 475 → x 475 ≤ (1293 * 475 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 475 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 475 LOT_G6 ((1293 * 475 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d475 v0

theorem exc_G6_478 : ∀ x, Node D_G6 1293 494 x 478 → x 478 ≤ (1293 * 478 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 478 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 478 LOT_G6 ((1293 * 478 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d478 v0

theorem exc_G6_480 : ∀ x, Node D_G6 1293 494 x 480 → x 480 ≤ (1293 * 480 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 480 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 480 LOT_G6 ((1293 * 480 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d480 v0

theorem exc_G6_483 : ∀ x, Node D_G6 1293 494 x 483 → x 483 ≤ (1293 * 483 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 483 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 483 LOT_G6 ((1293 * 483 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d483 v0

theorem exc_G6_486 : ∀ x, Node D_G6 1293 494 x 486 → x 486 ≤ (1293 * 486 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 486 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 486 LOT_G6 ((1293 * 486 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d486 v0

theorem exc_G6_488 : ∀ x, Node D_G6 1293 494 x 488 → x 488 ≤ (1293 * 488 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 488 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 488 LOT_G6 ((1293 * 488 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d488 v0

theorem exc_G6_491 : ∀ x, Node D_G6 1293 494 x 491 → x 491 ≤ (1293 * 491 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 491 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 491 LOT_G6 ((1293 * 491 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d491 v0

theorem exc_G6_493 : ∀ x, Node D_G6 1293 494 x 493 → x 493 ≤ (1293 * 493 - 1490 - 1) / 494 → False := by
  have S := setup_G6.mono (show 493 ≤ 495 by norm_num)
  have v0 := valid_zero D_G6 1293 494 493 LOT_G6 ((1293 * 493 - 1490 - 1) / 494)
  exact no_node_of_valid S _ go_G6_d493 v0

theorem excAll_G6 : ∀ n ∈ exc_G6, ∀ x, Node D_G6 1293 494 x n → x n ≤ (1293 * n - 1490 - 1) / 494 → False := by
  intro n hn
  simp only [exc_G6, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exc_G6_324
  · exact exc_G6_337
  · exact exc_G6_350
  · exact exc_G6_358
  · exact exc_G6_363
  · exact exc_G6_371
  · exact exc_G6_376
  · exact exc_G6_384
  · exact exc_G6_389
  · exact exc_G6_392
  · exact exc_G6_397
  · exact exc_G6_402
  · exact exc_G6_405
  · exact exc_G6_410
  · exact exc_G6_415
  · exact exc_G6_418
  · exact exc_G6_423
  · exact exc_G6_428
  · exact exc_G6_431
  · exact exc_G6_436
  · exact exc_G6_439
  · exact exc_G6_441
  · exact exc_G6_444
  · exact exc_G6_449
  · exact exc_G6_452
  · exact exc_G6_454
  · exact exc_G6_457
  · exact exc_G6_462
  · exact exc_G6_465
  · exact exc_G6_467
  · exact exc_G6_470
  · exact exc_G6_473
  · exact exc_G6_475
  · exact exc_G6_478
  · exact exc_G6_480
  · exact exc_G6_483
  · exact exc_G6_486
  · exact exc_G6_488
  · exact exc_G6_491
  · exact exc_G6_493

/-- Bounded excess for level G6: `1293 (b - a) ≤ 494 (s b - s a) + 1490`. -/
theorem sl_G6 : SL D_G6 1293 494 1490 :=
  sl_level_exc (by norm_num) hSL_G6 (by decide) nonode_G6 exc_G6 excAll_G6 psi_G6

end IndexCert.Levels
