import HalvedFib
import IndexCert
import Levels.G8.Chain
import Levels.F7.Chain

/-!
# The finite values: upper bounds from the certificates, lower bounds from rotations

Upper bounds: every `D`-free set `A ⊆ ℕ` satisfies `P · |A ∩ [0, L)| ≤ C · L + const`, from the
bounded-excess theorems `sl_*` of `Levels.Chain` (each proved from a kernel-checked certificate).
Lower bounds: explicit periodic sets of density exactly `C/P`.
-/

namespace HalvedFib

open IndexCert IndexCert.Levels

/-- `𝒢₆` and `𝒢₇`. -/
def G6 : List ℕ := [1, 4, 17, 72, 305, 1292]
def G7 : List ℕ := [1, 4, 17, 72, 305, 1292, 5473]
def G8 : List ℕ := [1, 4, 17, 72, 305, 1292, 5473, 23184]
/-- `ℱ ∩ [1, 2584]` and `ℱ ∩ [1, 10946]`. -/
def Fib2584 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584]
def Fib10946 : List ℕ :=
  [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946]

/-! ### Upper bounds (Theorems 1, 2 and 4 of the paper) -/

/-- **μ({1,4,17,72,305}) ≤ 13/34**, with no hypothesis. -/
theorem G5_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G5 A) (L : ℕ) :
    306 * cnt A 0 L ≤ 117 * L + 279 + 306 :=
  count_of_SL sl_G5 A hA L

/-- **μ({1,4,17,72,305,1292}) ≤ 494/1293.** -/
theorem G6_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G6 A) (L : ℕ) :
    1293 * cnt A 0 L ≤ 494 * L + 1490 + 1293 :=
  count_of_SL sl_G6 A hA L

/-- **μ({1,4,17,72,305,1292,5473}) ≤ 2091/5474 = 123/322.** -/
theorem G7_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G7 A) (L : ℕ) :
    5474 * cnt A 0 L ≤ 2091 * L + 7599 + 5474 :=
  count_of_SL sl_G7 A hA L

/-- **μ(𝒢₈) ≤ 8856/23185.** -/
theorem G8_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G8 A) (L : ℕ) :
    23185 * cnt A 0 L ≤ 8856 * L + 40986 + 23185 :=
  count_of_SL sl_G8 A hA L

/-- **μ(ℱ ∩ [1, 610]) ≤ 117/612 = 13/68**, with no hypothesis. -/
theorem Fib610_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib610 A) (L : ℕ) :
    612 * cnt A 0 L ≤ 117 * L + 657 + 612 :=
  count_of_SL sl_F5 A hA L

/-- **μ(ℱ ∩ [1, 2584]) ≤ 494/2586 = 247/1293.** -/
theorem Fib2584_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib2584 A) (L : ℕ) :
    2586 * cnt A 0 L ≤ 494 * L + 3750 + 2586 :=
  count_of_SL sl_F6 A hA L

/-- **μ(ℱ ∩ [1, 10946]) ≤ 2091/10948.** -/
theorem Fib10946_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib10946 A) (L : ℕ) :
    10948 * cnt A 0 L ≤ 2091 * L + 19924 + 10948 :=
  count_of_SL sl_F7 A hA L

/-- Avoiding more differences can only lower the count bound: a bound proved for `D` holds for
every `D' ⊇ D`.  (Used for `ℱ ∩ [1, F]` with `F` between two even Fibonacci numbers.) -/
theorem DFree.mono {D D' : List ℕ} (h : ∀ d ∈ D, d ∈ D') {A : Set ℕ} (hA : DFree D' A) :
    DFree D A := fun a ha b hb d hd => hA a ha b hb d (h d hd)

/-! ### Lower bounds (Proposition 8 and the doubled sets) -/

def R6 : ℕ → Bool := fun r => decide (494 * r % 1293 < 494)
def R7 : ℕ → Bool := fun r => decide (123 * r % 322 < 123)
def R8 : ℕ → Bool := fun r => decide (8856 * r % 23185 < 8856)

theorem G6_lower : DFree G6 (Per 1293 R6) ∧ ∀ k, cnt (Per 1293 R6) 0 (1293 * k) = 494 * k := by
  refine ⟨dfree_of_perFree G6 1293 (by norm_num) R6 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 1293 R6) 0 1293 = 494 by decide +kernel, Nat.mul_comm]

theorem G7_lower : DFree G7 (Per 322 R7) ∧ ∀ k, cnt (Per 322 R7) 0 (322 * k) = 123 * k := by
  refine ⟨dfree_of_perFree G7 322 (by norm_num) R7 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 322 R7) 0 322 = 123 by decide +kernel, Nat.mul_comm]

theorem G8_lower : DFree G8 (Per 23185 R8) ∧
    ∀ k, cnt (Per 23185 R8) 0 (23185 * k) = 8856 * k := by
  refine ⟨dfree_of_perFree G8 23185 (by norm_num) R8 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 23185 R8) 0 23185 = 8856 by decide +kernel, Nat.mul_comm]

/-- `ℱ ∩ [1, 10945]` and `ℱ ∩ [1, 46367]`: the largest sets for staircase steps 6 and 7. -/
def Fib10945 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584,
  4181, 6765]
def Fib46367 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584,
  4181, 6765, 10946, 17711, 28657]

/-- Doubled rotation sets for staircase steps 6 and 7: they avoid every Fibonacci number below
the next even one, and have density `494/2586` and `2091/10948`. -/
theorem Fib_lower_67 :
    DFree Fib10945 (Per 2586 (E 494 1293)) ∧ cnt (Per 2586 (E 494 1293)) 0 2586 = 494 ∧
    DFree Fib46367 (Per 10948 (E 2091 5474)) ∧ cnt (Per 10948 (E 2091 5474)) 0 10948 = 2091 := by
  refine ⟨dfree_of_perFree _ _ (by norm_num) _ (by decide +kernel), by decide +kernel,
    dfree_of_perFree _ _ (by norm_num) _ (by decide +kernel), by decide +kernel⟩

/-- `ℱ ∩ [1, 196417]`: the largest set for staircase step 8. -/
def Fib196417 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584,
  4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393]

set_option maxHeartbeats 0 in
/-- Doubled rotation set for staircase step 8: density `8856/46370 = 4428/23185`. -/
theorem Fib_lower_8 :
    DFree Fib196417 (Per 46370 (E 8856 23185)) ∧ cnt (Per 46370 (E 8856 23185)) 0 46370 = 8856 :=
  ⟨dfree_of_perFree _ _ (by norm_num) _ (by decide +kernel), by decide +kernel⟩

end HalvedFib

#print axioms HalvedFib.G7_upper
#print axioms HalvedFib.G8_upper
#print axioms HalvedFib.G8_lower
#print axioms HalvedFib.Fib10946_upper
#print axioms HalvedFib.G6_lower
#print axioms HalvedFib.Fib_lower_67
#print axioms HalvedFib.Fib_lower_8
#print axioms HalvedFib.G5_upper
#print axioms HalvedFib.G6_upper
#print axioms HalvedFib.Fib610_upper
#print axioms HalvedFib.Fib2584_upper
#print axioms HalvedFib.G7_lower
