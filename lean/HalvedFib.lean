import Mathlib

/-!
# Sets avoiding the differences 1, 4, 17, 72 (and 305)

Formalisation of the certificate lemma, of the exhaustive search for the small cases, and of
the rotation lower bounds, for the paper "Sets of integers avoiding the differences
1, 4, 17, 72 and 305".
-/

namespace HalvedFib

/-- `A` is `D`-free: no two elements of `A` differ by an element of `D`. -/
def DFree (D : List ℕ) (A : Set ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ D, a + d ≠ b

/-- `cnt A a L` is the number of elements of `A` in `[a, a + L)`. -/
def cnt (A : Set ℕ) [DecidablePred (· ∈ A)] (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => cnt A a L + if a + L ∈ A then 1 else 0

section cnt
variable (A : Set ℕ) [DecidablePred (· ∈ A)]

theorem cnt_le (a L : ℕ) : cnt A a L ≤ L := by
  induction L with
  | zero => simp [cnt]
  | succ L ih => simp only [cnt]; split <;> omega

theorem cnt_add (a L₁ L₂ : ℕ) : cnt A a (L₁ + L₂) = cnt A a L₁ + cnt A (a + L₁) L₂ := by
  induction L₂ with
  | zero => simp [cnt]
  | succ L ih =>
    rw [← Nat.add_assoc, cnt, ih, cnt, Nat.add_assoc a L₁ L]; ring

theorem cnt_eq_zero (a L : ℕ) (h : ∀ i < L, a + i ∉ A) : cnt A a L = 0 := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    simp only [cnt]
    rw [ih (fun i hi => h i (by omega)), if_neg (h L (by omega))]

theorem card_filter_range (a L : ℕ) :
    ((Finset.range L).filter (fun i => a + i ∈ A)).card = cnt A a L := by
  induction L with
  | zero => simp [cnt]
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt, ← ih]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

end cnt

/-! ### Bad sets and the certificate lemma -/

/-- A bad set for `D`, `C/P` and `Y` (Definition 7 of the paper). -/
def IsBad (D : List ℕ) (C P Y : ℕ) (S : Finset ℕ) : Prop :=
  0 ∈ S ∧ (∀ x ∈ S, x ≤ Y) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ D, a + d ≠ b) ∧
  (∀ x ∈ S, 0 < x → C * x < P * (S.filter (· < x)).card) ∧
  C * (Y + 1) < P * S.card

/-- The certificate lemma (Lemma 8 of the paper), in the block form (1). -/
theorem cert_block (D : List ℕ) (C P Y : ℕ) (hno : ∀ S, ¬ IsBad D C P Y S)
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree D A) :
    ∀ m a, a ∈ A → P * cnt A a m ≤ C * m + P * (Y + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha
  by_cases hm : m ≤ Y + 1
  · have := cnt_le A a m
    have : P * cnt A a m ≤ P * (Y + 1) := Nat.mul_le_mul_left P (by omega)
    omega
  push Not at hm
  -- the translate of A ∩ [a, a + Y] to 0
  set S : Finset ℕ := (Finset.range (Y + 1)).filter (fun i => a + i ∈ A) with hS
  have hfilt : ∀ x, x ≤ Y + 1 → (S.filter (· < x)).card = cnt A a x := by
    intro x hx
    rw [← card_filter_range]
    congr 1
    ext i
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  have hcard : S.card = cnt A a (Y + 1) := card_filter_range A a (Y + 1)
  have hnb := hno S
  simp only [IsBad, not_and_or, not_forall, not_lt, exists_prop] at hnb
  rcases hnb with h0 | hY | hD | ⟨x, hxS, hx0, hx⟩ | hii
  · exact absurd (by simp [hS, ha]) h0
  · obtain ⟨x, hx, hxY⟩ := hY
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hx
    omega
  · obtain ⟨u, hu, v, hv, d, hd, huv⟩ := hD
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hu hv
    exact absurd (by omega : (a + u) + d = a + v) (hA _ hu.2 _ hv.2 d hd)
  · -- (i) fails at x: cut at a + x
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hxS
    rw [hfilt x (by omega)] at hx
    have hsplit := cnt_add A a x (m - x)
    rw [show x + (m - x) = m by omega] at hsplit
    have := ih (m - x) (by omega) (a + x) hxS.2
    rw [hsplit, Nat.mul_add]
    have : C * x + C * (m - x) = C * m := by rw [← Nat.mul_add]; congr 1; omega
    omega
  · -- (ii) fails
    rw [hcard] at hii
    by_cases hex : ∃ i, i < m - (Y + 1) ∧ a + (Y + 1) + i ∈ A
    · -- the least element a' of A in [a + Y + 1, a + m)
      classical
      let i₀ := Nat.find hex
      have hi₀ : i₀ < m - (Y + 1) ∧ a + (Y + 1) + i₀ ∈ A := Nat.find_spec hex
      have hmin : ∀ i < i₀, a + (Y + 1) + i ∉ A := by
        intro i hi h
        exact Nat.find_min hex hi ⟨by omega, h⟩
      have h1 := cnt_add A a (Y + 1) (m - (Y + 1))
      have h2 := cnt_add A (a + (Y + 1)) i₀ (m - (Y + 1) - i₀)
      have hz := cnt_eq_zero A (a + (Y + 1)) i₀ hmin
      rw [show Y + 1 + (m - (Y + 1)) = m by omega] at h1
      rw [show i₀ + (m - (Y + 1) - i₀) = m - (Y + 1) by omega, hz, Nat.zero_add] at h2
      have := ih (m - (Y + 1) - i₀) (by omega) (a + (Y + 1) + i₀) hi₀.2
      rw [h1, h2, Nat.mul_add]
      have : C * (Y + 1) + C * (m - (Y + 1) - i₀) ≤ C * m := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C (by omega)
      omega
    · push Not at hex
      have h1 := cnt_add A a (Y + 1) (m - (Y + 1))
      rw [show Y + 1 + (m - (Y + 1)) = m by omega,
        cnt_eq_zero A _ _ (fun i hi => hex i hi), Nat.add_zero] at h1
      rw [h1]
      have : C * (Y + 1) ≤ C * m := Nat.mul_le_mul_left C (by omega)
      omega

/-- The certificate lemma: if there is no bad set, every `D`-free set `A` satisfies
`P · |A ∩ [0, N)| ≤ C · N + P · (Y + 1)` for all `N`. -/
theorem cert_sound (D : List ℕ) (C P Y : ℕ) (hno : ∀ S, ¬ IsBad D C P Y S)
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree D A) (N : ℕ) :
    P * cnt A 0 N ≤ C * N + P * (Y + 1) := by
  classical
  by_cases hex : ∃ i, i < N ∧ i ∈ A
  · let a := Nat.find hex
    have ha : a < N ∧ a ∈ A := Nat.find_spec hex
    have hmin : ∀ i < a, 0 + i ∉ A := fun i hi h => Nat.find_min hex hi ⟨by omega, by simpa using h⟩
    have h1 := cnt_add A 0 a (N - a)
    rw [show a + (N - a) = N by omega, cnt_eq_zero A 0 a hmin, Nat.zero_add,
      Nat.zero_add] at h1
    have := cert_block D C P Y hno A hA (N - a) a ha.2
    rw [h1]
    have : C * (N - a) ≤ C * N := Nat.mul_le_mul_left C (by omega)
    omega
  · push Not at hex
    rw [cnt_eq_zero A 0 N (fun i hi => by simpa using hex i hi)]
    omega

/-! ### The exhaustive search -/

/-- Candidates for the next element after the current set `s` (listed in decreasing order,
largest element `h`): integers `x` with `h < x ≤ Y` that keep condition (i) and do not
differ from an element of `s` by an element of `D`. -/
def cands (D : List ℕ) (C P Y : ℕ) (s : List ℕ) (h : ℕ) : List ℕ :=
  (List.range' (h + 1) (Y - h)).filter
    (fun x => decide (C * x < P * s.length) && s.all (fun y => D.all (fun d => y + d != x)))

/-- `ok … fuel s = true` means: no set in the search subtree below `s` satisfies (ii). -/
def ok (D : List ℕ) (C P Y : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel + 1, s =>
      !(decide (C * (Y + 1) < P * s.length)) &&
      (cands D C P Y s (s.headD 0)).all (fun x => ok D C P Y fuel (x :: s))

/-- `s` lists, without repetition and with largest element `h` first, exactly the elements
of `S` that are `≤ h`. -/
def Pref (s : List ℕ) (h : ℕ) (S : Finset ℕ) : Prop :=
  s.headD 0 = h ∧ s ≠ [] ∧ s.Nodup ∧ ∀ y, y ∈ s ↔ y ∈ S ∧ y ≤ h

theorem ok_sound (D : List ℕ) (C P Y : ℕ) :
    ∀ fuel s h (S : Finset ℕ), ok D C P Y fuel s = true → Pref s h S → IsBad D C P Y S → False := by
  intro fuel
  induction fuel with
  | zero => intro s h S hok; simp [ok] at hok
  | succ fuel ih =>
    intro s h S hok hpref hbad
    obtain ⟨hhead, hne, hnd, hmem⟩ := hpref
    obtain ⟨h0, hY, hD, hi, hii⟩ := hbad
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true] at hok
    obtain ⟨hlen, hall⟩ := hok
    have hlenS : s.length = (S.filter (· ≤ h)).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext y; simp [hmem]
    by_cases hex : ∃ x ∈ S, h < x
    · classical
      let x := Nat.find (p := fun x => x ∈ S ∧ h < x) (by obtain ⟨x, hx, hx'⟩ := hex; exact ⟨x, hx, hx'⟩)
      have hx : x ∈ S ∧ h < x := Nat.find_spec (p := fun x => x ∈ S ∧ h < x) _
      have hxmin : ∀ z, z ∈ S → h < z → x ≤ z := fun z hz hz' =>
        Nat.find_min' (p := fun x => x ∈ S ∧ h < x) _ ⟨hz, hz'⟩
      have hfx : S.filter (· < x) = S.filter (· ≤ h) := by
        ext z; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hzx⟩
          refine ⟨hz, ?_⟩
          by_contra hc; push Not at hc
          exact absurd (hxmin z hz hc) (by omega)
        · rintro ⟨hz, hzh⟩; exact ⟨hz, by omega⟩
      have hxc : x ∈ cands D C P Y s h := by
        simp only [cands, List.mem_filter, List.mem_range', Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, bne_iff_ne, ne_eq]
        refine ⟨⟨x - (h + 1), by have := hY x hx.1; omega, by omega⟩, ?_, ?_⟩
        · rw [hlenS, ← hfx]; exact hi x hx.1 (by omega)
        · intro y hy d hd
          exact hD y ((hmem y).1 hy).1 x hx.1 d hd
      rw [hhead] at hall
      refine ih (x :: s) x S (hall x hxc) ⟨rfl, by simp, ?_, ?_⟩ ⟨h0, hY, hD, hi, hii⟩
      · refine List.nodup_cons.2 ⟨fun hxs => ?_, hnd⟩
        have := ((hmem x).1 hxs).2; omega
      · intro y
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hy)
          · exact ⟨hx.1, le_rfl⟩
          · have := (hmem y).1 hy; exact ⟨this.1, by omega⟩
        · rintro ⟨hyS, hyx⟩
          by_cases hyh : y ≤ h
          · exact Or.inr ((hmem y).2 ⟨hyS, hyh⟩)
          · left; have := hxmin y hyS (by omega); omega
    · push Not at hex
      have : S.filter (· ≤ h) = S := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hex z
      rw [hlenS, this] at hlen
      omega

/-- If the search succeeds, there is no bad set. -/
theorem no_bad_of_ok (D : List ℕ) (C P Y fuel : ℕ) (h : ok D C P Y fuel [0] = true) :
    ∀ S, ¬ IsBad D C P Y S := by
  intro S hbad
  refine ok_sound D C P Y fuel [0] 0 S h ⟨rfl, by simp, by simp, ?_⟩ hbad
  intro y; simp only [List.mem_singleton]
  constructor
  · rintro rfl; exact ⟨hbad.1, le_rfl⟩
  · rintro ⟨-, hy⟩; omega

/-- Upper bound from a successful search. -/
theorem upper_of_ok (D : List ℕ) (C P Y fuel : ℕ) (h : ok D C P Y fuel [0] = true)
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree D A) (N : ℕ) :
    P * cnt A 0 N ≤ C * N + P * (Y + 1) :=
  cert_sound D C P Y (no_bad_of_ok D C P Y fuel h) A hA N

/-! ### Lower bounds: periodic sets -/

/-- A periodic set given by its residues modulo `m`. -/
def Per (m : ℕ) (R : ℕ → Bool) : Set ℕ := {n | R (n % m) = true}

instance (m : ℕ) (R : ℕ → Bool) : DecidablePred (· ∈ Per m R) :=
  fun n => inferInstanceAs (Decidable (R (n % m) = true))

/-- A finite check on residues that implies `D`-freeness of a periodic set. -/
def perFree (D : List ℕ) (m : ℕ) (R : ℕ → Bool) : Bool :=
  (List.range m).all fun r => D.all fun d => !(R r && R ((r + d) % m))

theorem dfree_of_perFree (D : List ℕ) (m : ℕ) (hm : 0 < m) (R : ℕ → Bool)
    (h : perFree D m R = true) : DFree D (Per m R) := by
  intro a ha b hb d hd hab
  simp only [perFree, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  simp only [Per, Set.mem_setOf_eq] at ha hb
  have := h (a % m) (Nat.mod_lt _ hm) d hd
  rw [show (a % m + d) % m = b % m by rw [← hab, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]] at this
  rcases this with h1 | h1 <;> simp_all

theorem cnt_per (m : ℕ) (R : ℕ → Bool) (k : ℕ) :
    cnt (Per m R) 0 (m * k) = k * cnt (Per m R) 0 m := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [Nat.mul_succ, cnt_add, ih, Nat.zero_add, Nat.succ_mul]
    congr 1
    -- shifting by a multiple of the period
    have : ∀ L, cnt (Per m R) (m * k) L = cnt (Per m R) 0 L := by
      intro L
      induction L with
      | zero => simp [cnt]
      | succ L ihL =>
        have hmod : (m * k + L) % m = (0 + L) % m := by
          rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_left]
        rw [cnt, cnt, ihL]
        simp only [Per, Set.mem_setOf_eq, hmod]
    exact this m

/-! ### The results -/

/-- `ℱ ∩ [1, F]` as lists. -/
def G1 : List ℕ := [1]
def G2 : List ℕ := [1, 4]
def G3 : List ℕ := [1, 4, 17]
def G4 : List ℕ := [1, 4, 17, 72]
def G5 : List ℕ := [1, 4, 17, 72, 305]
def Fib3 : List ℕ := [1, 2, 3]
def Fib8 : List ℕ := [1, 2, 3, 5, 8]
def Fib34 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34]
def Fib144 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]
def Fib610 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610]
def Fib1597 : List ℕ := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597]

theorem search_G1 : ok G1 1 2 1 3 [0] = true := by decide +kernel
theorem search_G2 : ok G2 2 5 4 6 [0] = true := by decide +kernel
theorem search_G3 : ok G3 7 18 17 19 [0] = true := by decide +kernel
theorem search_G4 : ok G4 28 73 72 74 [0] = true := by decide +kernel
theorem search_Fib3 : ok Fib3 1 4 3 5 [0] = true := by decide +kernel
theorem search_Fib8 : ok Fib8 1 5 9 11 [0] = true := by decide +kernel
theorem search_Fib34 : ok Fib34 7 36 35 37 [0] = true := by decide +kernel
theorem search_Fib144 : ok Fib144 14 73 145 147 [0] = true := by decide +kernel

/-- **μ({1,4,17,72}) ≤ 28/73**, in finitary form. -/
theorem G4_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G4 A) (N : ℕ) :
    73 * cnt A 0 N ≤ 28 * N + 73 * 73 :=
  upper_of_ok G4 28 73 72 74 search_G4 A hA N

/-- The rotation set `{n : 28 n mod 73 < 28}`. -/
def R4 : ℕ → Bool := fun r => decide (28 * r % 73 < 28)

theorem G4_lower : DFree G4 (Per 73 R4) ∧ ∀ k, cnt (Per 73 R4) 0 (73 * k) = 28 * k := by
  refine ⟨dfree_of_perFree G4 73 (by norm_num) R4 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 73 R4) 0 73 = 28 by decide +kernel, Nat.mul_comm]

theorem G1_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G1 A) (N : ℕ) :
    2 * cnt A 0 N ≤ 1 * N + 2 * 2 := upper_of_ok G1 1 2 1 3 search_G1 A hA N
theorem G2_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G2 A) (N : ℕ) :
    5 * cnt A 0 N ≤ 2 * N + 5 * 5 := upper_of_ok G2 2 5 4 6 search_G2 A hA N
theorem G3_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G3 A) (N : ℕ) :
    18 * cnt A 0 N ≤ 7 * N + 18 * 18 := upper_of_ok G3 7 18 17 19 search_G3 A hA N

def R1 : ℕ → Bool := fun r => decide (r % 2 < 1)
def R2 : ℕ → Bool := fun r => decide (2 * r % 5 < 2)
def R3 : ℕ → Bool := fun r => decide (7 * r % 18 < 7)

theorem G1_lower : DFree G1 (Per 2 R1) ∧ ∀ k, cnt (Per 2 R1) 0 (2 * k) = 1 * k := by
  refine ⟨dfree_of_perFree G1 2 (by norm_num) R1 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 2 R1) 0 2 = 1 by decide +kernel, Nat.mul_comm]
theorem G2_lower : DFree G2 (Per 5 R2) ∧ ∀ k, cnt (Per 5 R2) 0 (5 * k) = 2 * k := by
  refine ⟨dfree_of_perFree G2 5 (by norm_num) R2 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 5 R2) 0 5 = 2 by decide +kernel, Nat.mul_comm]
theorem G3_lower : DFree G3 (Per 18 R3) ∧ ∀ k, cnt (Per 18 R3) 0 (18 * k) = 7 * k := by
  refine ⟨dfree_of_perFree G3 18 (by norm_num) R3 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 18 R3) 0 18 = 7 by decide +kernel, Nat.mul_comm]

/-- The rotation set `{n : 13 n mod 34 < 13}` avoids `{1,4,17,72,305}`. -/
def R5 : ℕ → Bool := fun r => decide (13 * r % 34 < 13)

theorem G5_lower : DFree G5 (Per 34 R5) ∧ ∀ k, cnt (Per 34 R5) 0 (34 * k) = 13 * k := by
  refine ⟨dfree_of_perFree G5 34 (by norm_num) R5 (by decide +kernel), fun k => ?_⟩
  rw [cnt_per, show cnt (Per 34 R5) 0 34 = 13 by decide +kernel, Nat.mul_comm]

/-- **μ({1,4,17,72,305}) ≤ 13/34**, conditional on the outcome of the exhaustive search
(about 2·10¹⁰ nodes, too large to be checked inside Lean). -/
theorem G5_upper_of_search (hsearch : ∀ S, ¬ IsBad G5 13 34 310 S)
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree G5 A) (N : ℕ) :
    34 * cnt A 0 N ≤ 13 * N + 34 * 311 :=
  cert_sound G5 13 34 310 hsearch A hA N

/-! ### Fibonacci truncations (Theorem 2 of the paper) -/

theorem Fib3_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib3 A) (N : ℕ) :
    4 * cnt A 0 N ≤ 1 * N + 4 * 4 := upper_of_ok Fib3 1 4 3 5 search_Fib3 A hA N
theorem Fib8_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib8 A) (N : ℕ) :
    5 * cnt A 0 N ≤ 1 * N + 5 * 10 := upper_of_ok Fib8 1 5 9 11 search_Fib8 A hA N
theorem Fib34_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib34 A) (N : ℕ) :
    36 * cnt A 0 N ≤ 7 * N + 36 * 36 := upper_of_ok Fib34 7 36 35 37 search_Fib34 A hA N
theorem Fib144_upper (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib144 A) (N : ℕ) :
    73 * cnt A 0 N ≤ 14 * N + 73 * 146 := upper_of_ok Fib144 14 73 145 147 search_Fib144 A hA N

/-- Conditional on the second large search (about 2·10¹⁰ nodes). -/
theorem Fib610_upper_of_search (hsearch : ∀ S, ¬ IsBad Fib610 13 68 620 S)
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hA : DFree Fib610 A) (N : ℕ) :
    68 * cnt A 0 N ≤ 13 * N + 68 * 621 :=
  cert_sound Fib610 13 68 620 hsearch A hA N

/-- Doubled rotation sets: even numbers `2b` with `b` in the rotation set for `𝒢_K`. -/
def E (c m : ℕ) : ℕ → Bool := fun r => decide (r % 2 = 0 ∧ c * (r / 2) % m < c)

/-- The doubled rotation sets avoid every Fibonacci number below the next even one. -/
theorem Fib_lower :
    DFree [1, 2, 3, 5] (Per 4 (E 1 2)) ∧
    DFree [1, 2, 3, 5, 8, 13, 21] (Per 10 (E 2 5)) ∧
    DFree [1, 2, 3, 5, 8, 13, 21, 34, 55, 89] (Per 36 (E 7 18)) ∧
    DFree [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377] (Per 146 (E 28 73)) ∧
    DFree Fib1597 (Per 68 (E 13 34)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dfree_of_perFree _ _ (by norm_num) _ (by decide +kernel)

theorem Fib_lower_density :
    cnt (Per 4 (E 1 2)) 0 4 = 1 ∧ cnt (Per 10 (E 2 5)) 0 10 = 2 ∧
    cnt (Per 36 (E 7 18)) 0 36 = 7 ∧ cnt (Per 146 (E 28 73)) 0 146 = 28 ∧
    cnt (Per 68 (E 13 34)) 0 68 = 13 := by
  decide +kernel

end HalvedFib

#print axioms HalvedFib.G4_upper
#print axioms HalvedFib.G4_lower
#print axioms HalvedFib.Fib144_upper
#print axioms HalvedFib.Fib_lower
