import Mathlib

/-!
# μ(𝒢) = φ⁻² for the halved even Fibonacci numbers: the two formalised pieces

`𝒢 = {G_k : k ≥ 1}` with `G_k = F_{3k}/2` (1, 4, 17, 72, 305, …).

Counting is on `[0, N)`, as in the paper: `d̄(A) = limsup |A ∩ [0, N)| / N`.

1. Doubling step. If `A ⊆ ℤ` is `𝒢`-free then `2A` is Fibonacci-free, and
   `|A ∩ [0, N)| = |2A ∩ [0, 2N)|`. Hence any upper-density bound `c` for Fibonacci-free sets
   gives the bound `2c` for `𝒢`-free sets. With Srivastava's bound `c = 1/(2φ²)`, which is
   NOT formalised here and enters only as the hypothesis `SrivastavaUpper`, this gives `φ⁻²`.
2. Rotation lower bound. `S = {n : {n φ⁻²} < φ⁻²}` is `𝒢`-free, and
   `| |S ∩ [0, N)| - N φ⁻² | < 1` for every `N`, so its density exists and equals `φ⁻²`.
   No equidistribution theorem is needed: membership in `S` is the jump of `⌊n φ⁻²⌋`, so the
   count telescopes.
-/

namespace MuG

open Real Filter Topology goldenRatio

/-! ### The sequence `G` -/

/-- `G k = F_{3k} / 2`. -/
def G (k : ℕ) : ℕ := Nat.fib (3 * k) / 2

theorem fib_mod_two (n : ℕ) : Nat.fib n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      rw [Nat.fib_add_two, Nat.add_mod, ih n (by omega), ih (n + 1) (by omega)]
      split_ifs <;> omega

/-- `F_n` is even exactly when `3 ∣ n`. -/
theorem even_fib_iff (n : ℕ) : Nat.fib n % 2 = 0 ↔ n % 3 = 0 := by
  rw [fib_mod_two]; split_ifs with h <;> simp [h]

theorem two_mul_G (k : ℕ) : 2 * G k = Nat.fib (3 * k) :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((even_fib_iff _).2 (by omega)))

theorem G_values : G 1 = 1 ∧ G 2 = 4 ∧ G 3 = 17 ∧ G 4 = 72 ∧ G 5 = 305 := by decide

theorem G_rec (k : ℕ) : G (k + 2) = 4 * G (k + 1) + G k := by
  have a := two_mul_G k
  have b := two_mul_G (k + 1)
  have c := two_mul_G (k + 2)
  set n := 3 * k
  have e1 : 3 * (k + 1) = n + 3 := by omega
  have e2 : 3 * (k + 2) = n + 6 := by omega
  rw [e1] at b; rw [e2] at c
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  have h6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
  omega

/-! ### Difference-free sets and counting -/

/-- `A` is `𝒢`-free: no two elements of `A` differ by some `G k`, `k ≥ 1`. -/
def GFree (A : Set ℤ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ k ≥ 1, a - b ≠ (G k : ℤ)

/-- `B` is Fibonacci-free: no two elements of `B` differ by some `F_n`, `n ≥ 1`. -/
def FibFree (B : Set ℤ) : Prop := ∀ a ∈ B, ∀ b ∈ B, ∀ n ≥ 1, a - b ≠ (Nat.fib n : ℤ)

/-- `cnt A N = |A ∩ [0, N)|`. -/
noncomputable def cnt (A : Set ℤ) (N : ℕ) : ℕ := (A ∩ Set.Ico 0 (N : ℤ)).ncard

/-- `A` has upper density at most `c`, in the form
`∀ ε > 0, eventually |A ∩ [0, N)| ≤ (c + ε) N` (the `ε`-form of `limsup ≤ c`). -/
def UpperDensityLE (A : Set ℤ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (cnt A N : ℝ) ≤ (c + ε) * N

/-! ### Part 1: the doubling step -/

/-- `2A = {2a : a ∈ A}`. -/
def dbl (A : Set ℤ) : Set ℤ := (fun x : ℤ => 2 * x) '' A

/-- If `A` is `𝒢`-free then `2A` is Fibonacci-free. All differences in `2A` are even; an even
Fibonacci number is `F_{3k}` (`even_fib_iff`), and `2a - 2b = F_{3k}` means `a - b = G k`.
Odd Fibonacci differences cannot occur in `2A` at all. -/
theorem fibFree_dbl {A : Set ℤ} (hA : GFree A) : FibFree (dbl A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ n hn h
  simp only at h
  have hev : Nat.fib n % 2 = 0 := by omega
  obtain ⟨k, rfl⟩ : 3 ∣ n := Nat.dvd_of_mod_eq_zero ((even_fib_iff n).1 hev)
  have h2G := two_mul_G k
  exact hA a ha b hb k (by omega) (by omega)

theorem dbl_inter (A : Set ℤ) (N : ℕ) :
    dbl A ∩ Set.Ico 0 ((2 * N : ℕ) : ℤ) = (fun x : ℤ => 2 * x) '' (A ∩ Set.Ico 0 (N : ℤ)) := by
  ext x
  simp only [dbl, Set.mem_inter_iff, Set.mem_image, Set.mem_Ico]
  push_cast
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩; exact ⟨a, ⟨ha, by omega, by omega⟩, rfl⟩
  · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by omega, by omega⟩

/-- `|2A ∩ [0, 2N)| = |A ∩ [0, N)|`. -/
theorem cnt_dbl (A : Set ℤ) (N : ℕ) : cnt (dbl A) (2 * N) = cnt A N := by
  rw [cnt, cnt, dbl_inter, Set.ncard_image_of_injective _ (fun x y (h : 2 * x = 2 * y) => by omega)]

theorem cnt_nonneg_part (A : Set ℤ) (N : ℕ) : cnt (A ∩ Set.Ici 0) N = cnt A N := by
  unfold cnt; congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]; tauto

theorem GFree.mono {A B : Set ℤ} (h : B ⊆ A) (hA : GFree A) : GFree B :=
  fun a ha b hb => hA a (h ha) b (h hb)

/-- Doubling: an upper-density bound `c` for Fibonacci-free sets of nonnegative integers gives
the bound `2c` for `𝒢`-free sets. -/
theorem upper_of_fib (c : ℝ)
    (hF : ∀ B : Set ℤ, B ⊆ Set.Ici 0 → FibFree B → UpperDensityLE B c)
    (A : Set ℤ) (hA : GFree A) : UpperDensityLE A (2 * c) := by
  intro ε hε
  have hB : dbl (A ∩ Set.Ici 0) ⊆ Set.Ici 0 := by
    rintro _ ⟨a, ⟨_, ha⟩, rfl⟩; simp only [Set.mem_Ici] at ha ⊢; omega
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hF _ hB (fibFree_dbl (hA.mono Set.inter_subset_left)) (ε / 2) (by positivity))
  refine eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
  have h := hM (2 * N) (by omega)
  rw [cnt_dbl, cnt_nonneg_part] at h
  push_cast at h
  nlinarith

/-- Srivastava's theorem (Fibonacci Quarterly, July 2026), upper-bound half: every
Fibonacci-free set has upper density at most `1/(2φ²)`. NOT proved here; used only as a
hypothesis. -/
def SrivastavaUpper : Prop :=
  ∀ B : Set ℤ, B ⊆ Set.Ici 0 → FibFree B → UpperDensityLE B (1 / (2 * φ ^ 2))

/-- `φ⁻²`. -/
noncomputable def α : ℝ := (φ ^ 2)⁻¹

/-- Upper bound `μ(𝒢) ≤ φ⁻²`, conditional on Srivastava's bound. -/
theorem muG_upper (hS : SrivastavaUpper) (A : Set ℤ) (hA : GFree A) : UpperDensityLE A α := by
  have := upper_of_fib _ hS A hA
  convert this using 1
  unfold α; field_simp

/-! ### Part 2: the rotation lower bound -/

theorem α_eq : α = 2 - φ := by
  unfold α
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination (1 - φ) * goldenRatio_sq

theorem α_pos : 0 < α := by rw [α_eq]; linarith [goldenRatio_lt_two]
theorem α_lt_one : α < 1 := by rw [α_eq]; linarith [one_lt_goldenRatio]

/-- `α = (1 - |ψ|³)/2`. -/
theorem α_eq_psi : α = (1 - |ψ| ^ 3) / 2 := by
  rw [α_eq, abs_of_neg goldenConj_neg, ← one_sub_goldenConj]
  linear_combination (φ - 2) * goldenRatio_sq / 2

/-- `‖G_k φ⁻²‖ ≥ φ⁻²` for `k ≥ 1`: `G_k α` is at distance at least `α` from every integer.
(In fact `G_k α = (odd)/2 + ψ^{3k}/2`, so the distance is `½ - φ^{-3k}/2`.) -/
theorem G_far {k : ℕ} (hk : 1 ≤ k) (j : ℤ) : α ≤ |(G k : ℝ) * α - j| := by
  set n := 3 * k with hn
  have h2G := two_mul_G k
  have hodd : Nat.fib (n + 1) % 2 = 1 := by rw [fib_mod_two]; split_ifs <;> omega
  have hbin := fib_succ_sub_goldenRatio_mul_fib n
  have hGr : (G k : ℝ) = Nat.fib n / 2 := by rw [← h2G]; push_cast; ring
  set m : ℤ := 2 * Nat.fib n - Nat.fib (n + 1) - 2 * j with hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : m ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have hx : (G k : ℝ) * α - j = ((m : ℝ) + ψ ^ n) / 2 := by
    rw [hGr, α_eq, hm]; push_cast
    linear_combination (1 / 2 : ℝ) * hbin
  have hpsi : |ψ ^ n| ≤ |ψ| ^ 3 := by
    rw [abs_pow]
    have h0 : 0 ≤ |ψ| := abs_nonneg _
    have h1 : |ψ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [neg_one_lt_goldenConj, goldenConj_neg]
    exact pow_le_pow_of_le_one h0 h1 (by omega)
  have htri := abs_add_le ((m : ℝ) + ψ ^ n) (-(ψ ^ n))
  simp only [add_neg_cancel_right, abs_neg] at htri
  rw [hx, abs_div, abs_two, α_eq_psi]
  linarith

/-- The rotation set `S = {n : {n φ⁻²} < φ⁻²}`. -/
def S : Set ℤ := {n | Int.fract ((n : ℝ) * α) < α}

theorem S_GFree : GFree S := by
  intro a ha b hb k hk hab
  have hfar := G_far hk (⌊(a : ℝ) * α⌋ - ⌊(b : ℝ) * α⌋)
  have hG : (G k : ℝ) = (a : ℝ) - b := by exact_mod_cast hab.symm
  have e : ((a : ℝ) - b) * α - ((⌊(a : ℝ) * α⌋ - ⌊(b : ℝ) * α⌋ : ℤ) : ℝ) =
      Int.fract ((a : ℝ) * α) - Int.fract ((b : ℝ) * α) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor]; push_cast; ring
  rw [hG, e] at hfar
  have := Int.fract_nonneg ((a : ℝ) * α)
  have := Int.fract_nonneg ((b : ℝ) * α)
  simp only [S, Set.mem_ofPred_eq] at ha hb
  have : |Int.fract ((a : ℝ) * α) - Int.fract ((b : ℝ) * α)| < α :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Membership in `S` is the jump of `⌊n α⌋`. -/
theorem jump (x : ℝ) :
    (Int.fract (x + α) < α → ⌊x + α⌋ = ⌊x⌋ + 1) ∧
      (¬ Int.fract (x + α) < α → ⌊x + α⌋ = ⌊x⌋) := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have ha0 := α_pos
  have ha1 := α_lt_one
  by_cases h : (⌊x⌋ : ℝ) + 1 ≤ x + α
  · have e : ⌊x + α⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    refine ⟨fun _ => e, fun hn => absurd ?_ hn⟩
    rw [← Int.self_sub_floor, e]; push_cast; linarith
  · push Not at h
    have e : ⌊x + α⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    refine ⟨fun hl => absurd hl ?_, fun _ => e⟩
    rw [← Int.self_sub_floor, e, not_lt]; linarith

/-- Exact count: `|S ∩ [a, a - 1 + L]| = ⌊(a - 1 + L) α⌋ - ⌊(a - 1) α⌋`. -/
theorem card_S_Icc (a : ℤ) (L : ℕ) :
    ((S ∩ Set.Icc a (a - 1 + L)).ncard : ℤ) =
      ⌊((a - 1 + L : ℤ) : ℝ) * α⌋ - ⌊((a - 1 : ℤ) : ℝ) * α⌋ := by
  induction L with
  | zero =>
    rw [Set.Icc_eq_empty (by omega), Set.inter_empty, Set.ncard_empty]; simp
  | succ L ih =>
    set b : ℤ := a - 1 + L with hbdef
    have hb1 : a - 1 + ((L + 1 : ℕ) : ℤ) = b + 1 := by push_cast; ring
    rw [hb1]
    have hx : ((b + 1 : ℤ) : ℝ) * α = (b : ℝ) * α + α := by push_cast; ring
    have hfin : (S ∩ Set.Icc a b).Finite := (Set.finite_Icc a b).inter_of_right S
    by_cases hS : b + 1 ∈ S
    · have hset : S ∩ Set.Icc a (b + 1) = insert (b + 1) (S ∩ Set.Icc a b) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_insert_iff]
        constructor
        · rintro ⟨hxS, h1, h2⟩
          rcases (show x = b + 1 ∨ x ≤ b by omega) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hxS, h1, h⟩
        · rintro (rfl | ⟨hxS, h1, h2⟩)
          · exact ⟨hS, by omega, le_refl _⟩
          · exact ⟨hxS, h1, by omega⟩
      rw [hset, Set.ncard_insert_of_notMem (fun h => by have := h.2.2; omega) hfin]
      have hm : Int.fract ((b : ℝ) * α + α) < α := by rw [← hx]; exact hS
      rw [hx, (jump _).1 hm]
      simp only [Nat.cast_add, Nat.cast_one]; rw [ih]; ring
    · have hset : S ∩ Set.Icc a (b + 1) = S ∩ Set.Icc a b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨hxS, h1, h2⟩
          rcases (show x = b + 1 ∨ x ≤ b by omega) with h | h
          · exact absurd (h ▸ hxS) hS
          · exact ⟨hxS, h1, h⟩
        · rintro ⟨hxS, h1, h2⟩; exact ⟨hxS, h1, by omega⟩
      have hm : ¬ Int.fract ((b : ℝ) * α + α) < α := fun h => hS (by rw [← hx] at h; exact h)
      rw [hset, hx, (jump _).2 hm, ih]

/-- `| |S ∩ [0, N)| - N α | < 1` for every `N`. -/
theorem cnt_S (N : ℕ) : |(cnt S N : ℝ) - N * α| < 1 := by
  have h := card_S_Icc 0 N
  have hset : S ∩ Set.Ico 0 (N : ℤ) = S ∩ Set.Icc 0 (0 - 1 + (N : ℤ)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    exact and_congr_right fun _ => by omega
  have h' : (cnt S N : ℝ) = (⌊((N : ℤ) - 1 : ℤ) * α⌋ : ℝ) - (⌊((-1 : ℤ) : ℝ) * α⌋ : ℝ) := by
    rw [cnt, hset]
    have e1 : (0 : ℤ) - 1 + N = (N : ℤ) - 1 := by ring
    have e2 : (0 : ℤ) - 1 = -1 := by ring
    rw [e1, e2] at h
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
  have hf : ⌊((-1 : ℤ) : ℝ) * α⌋ = -1 := by
    rw [Int.floor_eq_iff]; have := α_pos; have := α_lt_one; push_cast; constructor <;> linarith
  rw [h', hf]
  have a1 := Int.floor_le ((((N : ℤ) - 1 : ℤ) : ℝ) * α)
  have a2 := Int.lt_floor_add_one ((((N : ℤ) - 1 : ℤ) : ℝ) * α)
  have := α_pos; have := α_lt_one
  push_cast at a1 a2 ⊢
  rw [abs_sub_lt_iff]; constructor <;> nlinarith

/-- The density of `S` exists and equals `φ⁻²`. -/
theorem S_density :
    Tendsto (fun N : ℕ => (cnt S N : ℝ) / N) atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have hN' : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 < N0 * ε := by rwa [div_lt_iff₀ hε] at hN0
  have hpos : (0 : ℝ) < N := by nlinarith
  rw [Real.dist_eq]
  have e : (cnt S N : ℝ) / N - α = ((cnt S N : ℝ) - N * α) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have := cnt_S N
  nlinarith

/-- Lower-bound half packaged: `S` is `𝒢`-free and `|S ∩ [0, N)|/N → φ⁻²`. -/
theorem muG_lower : GFree S ∧ Tendsto (fun N : ℕ => (cnt S N : ℝ) / N) atTop (𝓝 α) :=
  ⟨S_GFree, S_density⟩

/-- `μ(𝒢) = φ⁻²`, conditional on Srivastava's upper bound for Fibonacci-free sets. -/
theorem muG_eq (hS : SrivastavaUpper) :
    (∀ A, GFree A → UpperDensityLE A α) ∧ GFree S ∧
      Tendsto (fun N : ℕ => (cnt S N : ℝ) / N) atTop (𝓝 α) :=
  ⟨muG_upper hS, S_GFree, S_density⟩

end MuG

#print axioms MuG.upper_of_fib
#print axioms MuG.muG_lower
#print axioms MuG.muG_eq
