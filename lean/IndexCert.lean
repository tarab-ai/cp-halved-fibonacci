import Mathlib
import HalvedFib
import IndexDefs

/-!
# The first-return certificate in index space, with a checker that runs in the kernel

For a finite list `D` of positive integers and integers `0 < C < P`, a *node of depth `n`* is a
sequence `0 = x 0 < x 1 < … < x n` with no difference `x j - x i` (`i < j ≤ n`) in `D` and
`C · x m < P · m` for `1 ≤ m ≤ n` (Definition 13 of the paper: the walk from `0` has not yet
returned).

* `sl_of_depth` (Lemmas 14 and 15 of the paper): if there is no node of depth `N`, and every
  node of depth `n < N` has `P n ≤ C x n + Ψ`, then every `D`-free increasing sequence `s`
  satisfies `P (b - a) ≤ C (s b - s a) + Ψ` for all `a ≤ b`.  With `a = 0` this is the
  density bound.
* `go`: a checker for refutation certificates of "there is no node of depth `N`".  A
  certificate is a list of elimination steps on the finite domains `lo n ≤ x n ≤ hi n` of the
  index model (arc-consistency steps and probes); `go_sound` proves that a certificate the
  checker accepts really excludes every node.
-/

namespace IndexCert

/-- `s 0 < s 1 < … < s n`, and no difference `s j - s i` with `i < j ≤ n` lies in `D`. -/
def DSeq (D : List ℕ) (s : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i < n, s i < s (i + 1)) ∧ ∀ i j, i < j → j ≤ n → s j - s i ∉ D

/-- A node of depth `n` of the first-return tree for `D` and `C/P`. -/
def Node (D : List ℕ) (P C : ℕ) (x : ℕ → ℕ) (n : ℕ) : Prop :=
  x 0 = 0 ∧ DSeq D x n ∧ ∀ m, 1 ≤ m → m ≤ n → C * x m < P * m

/-- Bounded excess: every `D`-free increasing sequence satisfies
`P (b - a) ≤ C (s b - s a) + M`. -/
def SL (D : List ℕ) (P C M : ℕ) : Prop :=
  ∀ s n, DSeq D s n → ∀ a b, a ≤ b → b ≤ n → P * (b - a) ≤ C * (s b - s a) + M

section basic
variable {D : List ℕ} {s : ℕ → ℕ} {n : ℕ}

theorem DSeq.le_of_le (h : DSeq D s n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    s i + (j - i) ≤ s j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · subst h'; simp
    · have := ih (by omega) (by omega)
      have := h.1 j (by omega)
      omega

theorem DSeq.mono (h : DSeq D s n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : s i ≤ s j := by
  have := h.le_of_le hij hj; omega

theorem DSeq.restrict (h : DSeq D s n) {m : ℕ} (hm : m ≤ n) : DSeq D s m :=
  ⟨fun i hi => h.1 i (by omega), fun i j hij hj => h.2 i j hij (by omega)⟩

theorem DSeq.subset {D' : List ℕ} (hD : ∀ d ∈ D', d ∈ D) (h : DSeq D s n) : DSeq D' s n :=
  ⟨h.1, fun i j hij hj hd => h.2 i j hij hj (hD _ hd)⟩

theorem DSeq.shift (h : DSeq D s n) (a k : ℕ) (hak : a + k ≤ n) :
    DSeq D (fun m => s (a + m) - s a) k := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have h1 := h.1 (a + i) (by omega)
    have h2 := h.mono (show a ≤ a + i by omega) (by omega)
    simp only [← Nat.add_assoc]; omega
  · have h1 := h.mono (show a ≤ a + i by omega) (by omega)
    have h2 := h.mono (show a + i ≤ a + j by omega) (by omega)
    have := h.2 (a + i) (a + j) (by omega) (by omega)
    simp only
    rwa [show s (a + j) - s a - (s (a + i) - s a) = s (a + j) - s (a + i) by omega]

theorem SL.subset {D' : List ℕ} (hD : ∀ d ∈ D', d ∈ D) {P C M : ℕ} (h : SL D' P C M) :
    SL D P C M := fun s n hs => h s n (hs.subset hD)

end basic

/-- Lemmas 14 and 15 of the paper, combined: a depth bound and an excess bound for the nodes
give bounded excess for every `D`-free sequence. -/
theorem sl_of_depth (D : List ℕ) (P C N Ψ : ℕ) (hN : ∀ x, ¬ Node D P C x N)
    (hΨ : ∀ x n, n < N → Node D P C x n → P * n ≤ C * x n + Ψ) : SL D P C Ψ := by
  intro s n hs
  suffices H : ∀ k a, a + k ≤ n → P * k ≤ C * (s (a + k) - s a) + Ψ by
    intro a b hab hb
    have := H (b - a) a (by omega)
    rwa [show a + (b - a) = b by omega] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hak
  have hy := hs.shift a k hak
  by_cases hret : ∃ m, 1 ≤ m ∧ m ≤ k ∧ P * m ≤ C * (s (a + m) - s a)
  · obtain ⟨m, hm1, hmk, hm⟩ := hret
    have := ih (k - m) (by omega) (a + m) (by omega)
    rw [show a + m + (k - m) = a + k by omega] at this
    have h1 := hs.mono (show a ≤ a + m by omega) (by omega)
    have h2 := hs.mono (show a + m ≤ a + k by omega) (by omega)
    have e1 : P * k = P * m + P * (k - m) := by rw [← Nat.mul_add]; congr 1; omega
    have e2 : C * (s (a + k) - s a) = C * (s (a + m) - s a) + C * (s (a + k) - s (a + m)) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  · push Not at hret
    have hnode : Node D P C (fun m => s (a + m) - s a) k :=
      ⟨by simp, hy, fun m h1 h2 => hret m h1 h2⟩
    have hkN : k < N := by
      by_contra hk
      exact hN _ ⟨hnode.1, hnode.2.1.restrict (by omega), fun m h1 h2 => hnode.2.2 m h1 (by omega)⟩
    exact hΨ _ k hkN hnode

theorem foldl_max_le {α : Type*} (f : α → ℕ) (X : ℕ) :
    ∀ (l : List α) (acc : ℕ), acc ≤ X → (∀ t ∈ l, f t ≤ X) →
      l.foldl (fun a t => max a (f t)) acc ≤ X := by
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons t l ih =>
    intro acc h hl
    exact ih _ (max_le h (hl t (by simp))) (fun u hu => hl u (by simp [hu]))

theorem lo_le (D : List ℕ) (P C : ℕ) (SLs : List (ℕ × ℕ × ℕ))
    (hSL : ∀ t ∈ SLs, SL D t.1 t.2.1 t.2.2) (hpos : ∀ t ∈ SLs, 0 < t.2.1)
    {x : ℕ → ℕ} {N : ℕ} (hx : Node D P C x N) {n : ℕ} (hn : n ≤ N) : lo SLs n ≤ x n := by
  have hseq := hx.2.1
  have hxn : n ≤ x n := by have := hseq.le_of_le (Nat.zero_le n) hn; rw [hx.1] at this; omega
  refine foldl_max_le (fun t : ℕ × ℕ × ℕ => (t.1 * n - t.2.2 + t.2.1 - 1) / t.2.1) (x n) SLs n
    hxn (fun t ht => ?_)
  have h := hSL t ht x N hseq 0 n (Nat.zero_le n) hn
  rw [hx.1, Nat.sub_zero, Nat.sub_zero] at h
  have hc := hpos t ht
  rw [Nat.div_le_iff_le_mul_add_pred hc]
  have : t.2.1 * x n = x n * t.2.1 := Nat.mul_comm _ _
  omega

theorem le_hi {D : List ℕ} {P C : ℕ} (hC : 0 < C) {x : ℕ → ℕ} {N : ℕ} (hx : Node D P C x N)
    {n : ℕ} (hn : n ≤ N) : x n ≤ hi P C n := by
  unfold hi
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [hx.1]; exact Nat.zero_le _
  · have := hx.2.2 n h0 hn
    rw [Nat.le_div_iff_mul_le hC]
    have : x n * C = C * x n := Nat.mul_comm _ _
    omega

/-! ### Soundness of the checker -/

section sound
variable {D : List ℕ} {P C N : ℕ} {LOT CAP : ℕ}

/-- The node `x` avoids every eliminated pair of `E`. -/
def Holds (LOT : ℕ) (x : ℕ → ℕ) (E : ℕ) : Prop :=
  ∀ k, E.testBit k = true → x (k / 16) ≠ lot LOT (k / 16) + k % 16

def AllAsm (LOT : ℕ) (x : ℕ → ℕ) (st : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ f ∈ st, x f.2.1 = lot LOT f.2.1 + f.2.2

def Frames (LOT : ℕ) (x : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | f :: r => (f.2.2 < 16 ∧ (AllAsm LOT x r → Holds LOT x f.1)) ∧ Frames LOT x r

theorem holds_or_bit {x : ℕ → ℕ} {E j : ℕ} (h : Holds LOT x E)
    (hj : x (j / 16) ≠ lot LOT (j / 16) + j % 16) : Holds LOT x (E ||| 2 ^ j) := by
  intro k hk
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow] at hk
  rcases hk with hk | hk
  · exact h k hk
  · have : j = k := by simpa using hk
    subst this; exact hj

theorem bit_mask {n o k : ℕ} (ho : o < 16) (hk : ((65535 - 2 ^ o) * 2 ^ (n * 16)).testBit k = true) :
    k / 16 = n ∧ k % 16 ≠ o := by
  rw [Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hle, hb⟩ := hk
  have hlt : k - n * 16 < 16 := by
    by_contra hc
    have : 65535 - 2 ^ o < 2 ^ (k - n * 16) :=
      lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.sub_le 65535 _) (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (by omega : 16 ≤ k - n * 16))
    rw [Nat.testBit_eq_false_of_lt this] at hb
    exact absurd hb (by simp)
  refine ⟨by omega, ?_⟩
  have hk8 : k % 16 = k - n * 16 := by omega
  rw [hk8]
  intro he
  rw [he] at hb
  have key : ∀ o < 16, (65535 - 2 ^ o).testBit o = false := by decide
  rw [key o ho] at hb
  exact absurd hb (by simp)

theorem tb_eq (M k : ℕ) : tb M k = M.testBit k := by
  have : M.testBit k = (M >>> k).testBit 0 := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [this, Nat.testBit_zero]
  unfold tb
  rcases Nat.mod_two_eq_zero_or_one (M >>> k) with h | h <;> simp [h] <;> rfl

theorem tb_mask {D : List ℕ} {d : ℕ} (h : tb (mask D) d = true) : d ∈ D := by
  rw [tb_eq] at h
  induction D with
  | nil => simp [mask] at h
  | cons e D ih =>
    simp only [mask, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · simp [h]
    · simp [ih h]

theorem revLoop_spec {DM a va b lb F : ℕ} :
    ∀ cnt, revLoop DM a va b lb F cnt = true → ∀ k < cnt,
      tb F k = true ∨ confl DM a va b (lb + k) = true := by
  intro cnt
  induction cnt with
  | zero => intro _ k hk; omega
  | succ c ih =>
    intro h k hk
    simp only [revLoop, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

theorem wipeLoop_spec {F : ℕ} : ∀ cnt, wipeLoop F cnt = true → ∀ k < cnt, tb F k = true := by
  intro cnt
  induction cnt with
  | zero => intro _ k hk; omega
  | succ c ih =>
    intro h k hk
    simp only [wipeLoop, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

/-- Facts about a node used by the checker. -/
structure NodeFacts (DM : ℕ) (P C N : ℕ) (LOT CAP : ℕ) (x : ℕ → ℕ) : Prop where
  dom : ∀ n ≤ N, lot LOT n ≤ x n ∧ x n ≤ hiC P C N CAP n
  width : ∀ n ≤ N, hi P C n < lot LOT n + 16
  confl : ∀ a ≤ N, ∀ b ≤ N, confl DM a (x a) b (x b) = false

theorem hiC_le (P C N CAP b : ℕ) : hiC P C N CAP b ≤ hi P C b := by
  unfold hiC; cases Nat.beq b N <;> simp

theorem nodeFacts {DM : ℕ} {SLs : List (ℕ × ℕ × ℕ)} (hDM : ∀ d, tb DM d = true → d ∈ D)
    (hLOT : ∀ n ≤ N, lot LOT n = lo SLs n) (hC : 0 < C)
    (hSL : ∀ t ∈ SLs, SL D t.1 t.2.1 t.2.2)
    (hpos : ∀ t ∈ SLs, 0 < t.2.1) (hw : widthOK P C N LOT = true) {CAP : ℕ} {x : ℕ → ℕ}
    (hx : Node D P C x N) (hcap : x N ≤ CAP) : NodeFacts DM P C N LOT CAP x := by
  refine ⟨fun n hn => ⟨(hLOT n hn) ▸ lo_le D P C SLs hSL hpos hx hn, ?_⟩,
    fun n hn => ?_, fun a ha b hb => ?_⟩
  · have h1 := le_hi hC hx hn
    unfold hiC
    cases h : Nat.beq n N
    · simpa using h1
    · have := Nat.eq_of_beq_eq_true h
      subst this
      simpa using ⟨h1, hcap⟩
  · simp only [widthOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
    exact hw n (by omega)
  · have hseq := hx.2.1
    have hnot : ∀ d, d ∉ D → tb DM d = false := fun d hd => by
      cases h : tb DM d
      · rfl
      · exact absurd (hDM d h) hd
    unfold IndexCert.confl
    rcases Nat.lt_trichotomy a b with h1 | h1 | h1
    · have hlt : x a < x b := by have := hseq.le_of_le (le_of_lt h1) hb; omega
      have := hnot _ (hseq.2 a b h1 hb)
      simp [Nat.blt_eq, h1, hlt, this]
    · subst h1; simp [Nat.blt_eq]
    · have hlt : x b < x a := by have := hseq.le_of_le (le_of_lt h1) ha; omega
      have := hnot _ (hseq.2 b a h1 ha)
      simp [Nat.blt_eq, h1, hlt, this, Nat.lt_asymm h1]

/-- The value `x b` is not eliminated, so an arc-consistency step is sound. -/
theorem rev_sound {DM : ℕ} {x : ℕ → ℕ} (hf : NodeFacts DM P C N LOT CAP x) {E a o b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (hr : revOK DM P C N LOT CAP E a o b = true) (hE : Holds LOT x E) :
    x a ≠ lot LOT a + o := by
  intro hxa
  obtain ⟨hlo, hhi⟩ := hf.dom b hb
  have hwb := hf.width b hb
  have := hiC_le P C N CAP b
  rcases revLoop_spec _ hr (x b - lot LOT b) (by omega) with h | h
  · rw [tb_eq, Nat.testBit_shiftRight] at h
    have := hE _ h
    rw [show (b * 16 + (x b - lot LOT b)) / 16 = b by omega,
      show (b * 16 + (x b - lot LOT b)) % 16 = x b - lot LOT b by omega] at this
    omega
  · rw [← hxa, show lot LOT b + (x b - lot LOT b) = x b by omega, hf.confl a ha b hb] at h
    exact absurd h (by simp)

theorem wiped_sound {DM : ℕ} {x : ℕ → ℕ} (hf : NodeFacts DM P C N LOT CAP x) {E c : ℕ} (hc : c ≤ N)
    (hw : wiped P C N LOT CAP E c = true) (hE : Holds LOT x E) : False := by
  obtain ⟨hlo, hhi⟩ := hf.dom c hc
  have hwc := hf.width c hc
  have := hiC_le P C N CAP c
  have h := wipeLoop_spec _ hw (x c - lot LOT c) (by omega)
  rw [tb_eq, Nat.testBit_shiftRight] at h
  have := hE _ h
  rw [show (c * 16 + (x c - lot LOT c)) / 16 = c by omega,
    show (c * 16 + (x c - lot LOT c)) % 16 = x c - lot LOT c by omega] at this
  omega

theorem go_sound {DM : ℕ} {x : ℕ → ℕ} (hf : NodeFacts DM P C N LOT CAP x) :
    ∀ (is : List ℕ) (E : ℕ) (st : List (ℕ × ℕ × ℕ)), go DM P C N LOT CAP is E st = true →
      (AllAsm LOT x st → Holds LOT x E) → Frames LOT x st → False := by
  intro is
  induction is with
  | nil => intro E st h; simp [go] at h
  | cons i is ih =>
    intro E st hgo hE hfr
    unfold go at hgo
    by_cases h0 : i % 4 = 0
    · -- arc-consistency step
      rw [if_pos h0] at hgo
      by_cases h1 : (decide (i / 4 / 65536 / 16 ≤ N) && decide (i / 4 % 65536 ≤ N) &&
          revOK DM P C N LOT CAP E (i / 4 / 65536 / 16) (i / 4 / 65536 % 16) (i / 4 % 65536)) = true
      swap
      · rw [if_neg h1] at hgo; simp at hgo
      rw [if_pos h1] at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨ha, hb⟩, hr⟩ := h1
      refine ih _ st hgo (fun hA => holds_or_bit (hE hA) ?_) hfr
      rw [show (i / 4 / 65536 / 16 * 16 + i / 4 / 65536 % 16) / 16 = i / 4 / 65536 / 16 by omega,
        show (i / 4 / 65536 / 16 * 16 + i / 4 / 65536 % 16) % 16 = i / 4 / 65536 % 16 by omega]
      exact rev_sound hf ha hb hr (hE hA)
    rw [if_neg h0] at hgo
    by_cases h1 : i % 4 = 1
    · -- open a probe
      rw [if_pos h1] at hgo
      refine ih _ _ hgo (fun hA => ?_) ⟨⟨Nat.mod_lt _ (by norm_num), fun hA' => hE hA'⟩, hfr⟩
      have hA0 := hA (E, i / 4 / 16, i / 4 % 16) (by simp)
      have hA' : AllAsm LOT x st := fun f hf' => hA f (by simp [hf'])
      intro k hk
      rw [Nat.testBit_lor, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact hE hA' k hk
      · obtain ⟨hk1, hk2⟩ := bit_mask (Nat.mod_lt _ (by norm_num)) hk
        simp only at hA0
        rw [hk1, hA0]; omega
    rw [if_neg h1] at hgo
    by_cases h3 : i % 4 = 2
    · -- close a probe
      rw [if_pos h3] at hgo
      by_cases h2 : (decide (i / 4 ≤ N) && wiped P C N LOT CAP E (i / 4)) = true
      swap
      · rw [if_neg h2] at hgo; simp at hgo
      rw [if_pos h2] at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hc, hw⟩ := h2
      match st, hgo, hE, hfr with
      | [], _, hE, _ => exact wiped_sound hf hc hw (hE (by simp [AllAsm]))
      | (E', n, o) :: st', hgo, hE, hfr =>
        simp only at hgo
        have ho : o < 16 := hfr.1.1
        refine ih _ st' hgo (fun hA => holds_or_bit (hfr.1.2 hA) ?_) hfr.2
        rw [show (n * 16 + o) / 16 = n by omega, show (n * 16 + o) % 16 = o by omega]
        intro hxn
        refine wiped_sound hf hc hw (hE ?_)
        intro f hf'
        simp only [List.mem_cons] at hf'
        rcases hf' with rfl | hf'
        · exact hxn
        · exact hA f hf'
    rw [if_neg h3] at hgo
    simp at hgo

theorem run_sound {DM : ℕ} {x : ℕ → ℕ} (hf : NodeFacts DM P C N LOT CAP x) :
    ∀ (is : List ℕ) (E : ℕ) (st : List (ℕ × ℕ × ℕ)) (E' : ℕ) (st' : List (ℕ × ℕ × ℕ)),
      run DM P C N LOT CAP is E st = some (E', st') →
      (AllAsm LOT x st → Holds LOT x E) → Frames LOT x st →
      (AllAsm LOT x st' → Holds LOT x E') ∧ Frames LOT x st' := by
  intro is
  induction is with
  | nil => intro E st E' st' h hE hfr; simp [run] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hE, hfr⟩
  | cons i is ih =>
    intro E st E₁ st₁ hgo hE hfr
    unfold run at hgo
    by_cases h0 : i % 4 = 0
    · rw [if_pos h0] at hgo
      by_cases h1 : (decide (i / 4 / 65536 / 16 ≤ N) && decide (i / 4 % 65536 ≤ N) &&
          revOK DM P C N LOT CAP E (i / 4 / 65536 / 16) (i / 4 / 65536 % 16) (i / 4 % 65536)) = true
      swap
      · rw [if_neg h1] at hgo; simp at hgo
      rw [if_pos h1] at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨ha, hb⟩, hr⟩ := h1
      refine ih _ st _ _ hgo (fun hA => holds_or_bit (hE hA) ?_) hfr
      rw [show (i / 4 / 65536 / 16 * 16 + i / 4 / 65536 % 16) / 16 = i / 4 / 65536 / 16 by omega,
        show (i / 4 / 65536 / 16 * 16 + i / 4 / 65536 % 16) % 16 = i / 4 / 65536 % 16 by omega]
      exact rev_sound hf ha hb hr (hE hA)
    rw [if_neg h0] at hgo
    by_cases h1 : i % 4 = 1
    · rw [if_pos h1] at hgo
      refine ih _ _ _ _ hgo (fun hA => ?_) ⟨⟨Nat.mod_lt _ (by norm_num), fun hA' => hE hA'⟩, hfr⟩
      have hA0 := hA (E, i / 4 / 16, i / 4 % 16) (by simp)
      have hA' : AllAsm LOT x st := fun f hf' => hA f (by simp [hf'])
      intro k hk
      rw [Nat.testBit_lor, Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact hE hA' k hk
      · obtain ⟨hk1, hk2⟩ := bit_mask (Nat.mod_lt _ (by norm_num)) hk
        simp only at hA0
        rw [hk1, hA0]; omega
    rw [if_neg h1] at hgo
    by_cases h3 : i % 4 = 2
    · rw [if_pos h3] at hgo
      by_cases h2 : (decide (i / 4 ≤ N) && wiped P C N LOT CAP E (i / 4)) = true
      swap
      · rw [if_neg h2] at hgo; simp at hgo
      rw [if_pos h2] at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hc, hw⟩ := h2
      match st, hgo, hE, hfr with
      | [], hgo, _, _ => simp at hgo
      | (E', n, o) :: st', hgo, hE, hfr =>
        simp only at hgo
        have ho : o < 16 := hfr.1.1
        refine ih _ st' _ _ hgo (fun hA => holds_or_bit (hfr.1.2 hA) ?_) hfr.2
        rw [show (n * 16 + o) / 16 = n by omega, show (n * 16 + o) % 16 = o by omega]
        intro hxn
        refine wiped_sound hf hc hw (hE ?_)
        intro f hf'
        simp only [List.mem_cons] at hf'
        rcases hf' with rfl | hf'
        · exact hxn
        · exact hA f hf'
    rw [if_neg h3] at hgo
    simp at hgo

end sound

/-! ### From a certificate to a bound -/

/-- Hypotheses shared by the theorems below: the mask, the table of lower ends, and the
excess bounds of the lower levels. -/
structure Setup (D : List ℕ) (P C N : ℕ) (SLs : List (ℕ × ℕ × ℕ)) (DM LOT : ℕ) : Prop where
  hDM : ∀ d, tb DM d = true → d ∈ D
  hLOT : ∀ n ≤ N, lot LOT n = lo SLs n
  hC : 0 < C
  hSL : ∀ t ∈ SLs, SL D t.1 t.2.1 t.2.2
  hpos : ∀ t ∈ SLs, 0 < t.2.1
  hw : widthOK P C N LOT = true

theorem Setup.mono {D : List ℕ} {P C N : ℕ} {SLs : List (ℕ × ℕ × ℕ)} {DM LOT : ℕ}
    (S : Setup D P C N SLs DM LOT) {n : ℕ} (hn : n ≤ N) : Setup D P C n SLs DM LOT := by
  refine ⟨S.hDM, fun m hm => S.hLOT m (by omega), S.hC, S.hSL, S.hpos, ?_⟩
  have hw := S.hw
  simp only [widthOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw ⊢
  exact fun m hm => hw m (by omega)

/-- `E` is a valid set of eliminations: every node of depth `N` with `x N ≤ CAP` avoids all
of them. -/
def Valid (D : List ℕ) (P C N : ℕ) (LOT CAP : ℕ) (E : ℕ) : Prop :=
  ∀ x, Node D P C x N → x N ≤ CAP → Holds LOT x E

theorem valid_zero (D : List ℕ) (P C N : ℕ) (LOT CAP : ℕ) : Valid D P C N LOT CAP 0 :=
  fun _ _ _ k hk => by simp at hk

theorem tb_mask' (D : List ℕ) : ∀ d, tb (mask D) d = true → d ∈ D := fun _ h => tb_mask h

/-- A piece of a certificate, checked with no probe open at either end, keeps validity. -/
theorem valid_run {D : List ℕ} {P C N : ℕ} {SLs : List (ℕ × ℕ × ℕ)} {DM LOT CAP : ℕ}
    (S : Setup D P C N SLs DM LOT) {E E' : ℕ} (piece : List ℕ)
    (hrun : run DM P C N LOT CAP piece E [] = some (E', []))
    (hE : Valid D P C N LOT CAP E) : Valid D P C N LOT CAP E' := fun x hx hcap =>
  (run_sound (nodeFacts S.hDM S.hLOT S.hC S.hSL S.hpos S.hw hx hcap) piece E [] E' [] hrun
    (fun _ => hE x hx hcap) trivial).1 (by simp [AllAsm])

/-- The last piece of a certificate ends the proof: no node of depth `N` has `x N ≤ CAP`. -/
theorem no_node_of_valid {D : List ℕ} {P C N : ℕ} {SLs : List (ℕ × ℕ × ℕ)} {DM LOT CAP : ℕ}
    (S : Setup D P C N SLs DM LOT) {E : ℕ} (last : List ℕ)
    (hgo : go DM P C N LOT CAP last E [] = true) (hE : Valid D P C N LOT CAP E) :
    ∀ x, Node D P C x N → x N ≤ CAP → False := fun x hx hcap =>
  go_sound (nodeFacts S.hDM S.hLOT S.hC S.hSL S.hpos S.hw hx hcap) last E [] hgo
    (fun _ => hE x hx hcap) trivial

/-- With `CAP = hi P C N` the cap is no restriction. -/
theorem no_node_of_valid_hi {D : List ℕ} {P C N : ℕ} {SLs : List (ℕ × ℕ × ℕ)} {DM LOT : ℕ}
    (S : Setup D P C N SLs DM LOT) {E : ℕ} (last : List ℕ)
    (hgo : go DM P C N LOT (hi P C N) last E [] = true)
    (hE : Valid D P C N LOT (hi P C N) E) : ∀ x, ¬ Node D P C x N := fun x hx =>
  no_node_of_valid S last hgo hE x hx (le_hi S.hC hx le_rfl)

/-- A capped refutation bounds the excess at depth `n`: if no node of depth `n` has
`x n ≤ (P n - Ψ - 1) / C`, then every node of depth `n` has `P n ≤ C x n + Ψ`. -/
theorem psi_of_cap {D : List ℕ} {P C n Ψ : ℕ} (hC : 0 < C)
    (h : ∀ x, Node D P C x n → x n ≤ (P * n - Ψ - 1) / C → False) :
    ∀ x, Node D P C x n → P * n ≤ C * x n + Ψ := by
  intro x hx
  by_contra hlt
  refine h x hx ?_
  rw [Nat.le_div_iff_mul_le hC]
  have : x n * C = C * x n := Nat.mul_comm _ _
  omega

/-- One level: no node of depth `N`, and every depth `n < N` either has `P n ≤ C lo(n) + Ψ`
or is in the list `exc` of depths with a capped refutation.  Then bounded excess holds with
constant `Ψ`. -/
theorem sl_level_exc {D : List ℕ} {P C N Ψ : ℕ} {SLs : List (ℕ × ℕ × ℕ)}
    (hC : 0 < C) (hSL : ∀ t ∈ SLs, SL D t.1 t.2.1 t.2.2) (hpos : ∀ t ∈ SLs, 0 < t.2.1)
    (hN : ∀ x, ¬ Node D P C x N) (exc : List ℕ)
    (hexc : ∀ n ∈ exc, ∀ x, Node D P C x n → x n ≤ (P * n - Ψ - 1) / C → False)
    (hpsi : (List.range N).all
      (fun n => decide (P * n ≤ C * lo SLs n + Ψ) || exc.contains n) = true) :
    SL D P C Ψ := by
  refine sl_of_depth D P C N Ψ hN (fun x n hn hx => ?_)
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hpsi
  rcases hpsi n hn with h2 | h2
  · have h1 := lo_le D P C SLs hSL hpos hx (le_refl n)
    have : C * lo SLs n ≤ C * x n := Nat.mul_le_mul_left C h1
    omega
  · exact psi_of_cap hC (hexc n h2) x hx

theorem lot_eq {LOT : ℕ} {SLs : List (ℕ × ℕ × ℕ)} {N : ℕ} (h : lotOK LOT SLs N = true) :
    ∀ n ≤ N, lot LOT n = lo SLs n := by
  intro n hn
  simp only [lotOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h n (by omega)

open HalvedFib in
/-- Bounded excess gives the density bound for sets:
`P · |A ∩ [0, L)| ≤ C · L + M + P` for every `D`-free set `A`. -/
theorem count_of_SL {D : List ℕ} {P C M : ℕ} (h : SL D P C M) (A : Set ℕ)
    [DecidablePred (· ∈ A)] (hA : DFree D A) (L : ℕ) : P * cnt A 0 L ≤ C * L + M + P := by
  have hc : cnt A 0 L = Nat.count (· ∈ A) L := by
    induction L with
    | zero => simp [cnt]
    | succ L ih => rw [cnt, Nat.count_succ, ih, Nat.zero_add]
  rw [hc]
  set k := Nat.count (· ∈ A) L with hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]; omega
  have hfin : ∀ j, j < k → ∀ hf : (Set.ofPred (· ∈ A)).Finite, j < hf.toFinset.card :=
    fun j hj hf => lt_of_lt_of_le hj (Nat.count_le_card hf L)
  let s := Nat.nth (· ∈ A)
  have hseq : DSeq D s (k - 1) := by
    refine ⟨fun i hi => Nat.nth_lt_nth' (by omega) (hfin (i + 1) (by omega)), ?_⟩
    intro i j hij hj hd
    have hlt : s i < s j := Nat.nth_lt_nth' hij (hfin j (by omega))
    have hi : s i ∈ A := Nat.nth_mem i (hfin i (by omega))
    have hjA : s j ∈ A := Nat.nth_mem j (hfin j (by omega))
    exact hA _ hi _ hjA _ hd (by omega)
  have := h s (k - 1) hseq 0 (k - 1) (Nat.zero_le _) le_rfl
  have hL : s (k - 1) < L := Nat.nth_lt_of_lt_count (by omega)
  have : C * (s (k - 1) - s 0) ≤ C * L := Nat.mul_le_mul_left C (by omega)
  have e : P * k = P * (k - 1 - 0) + P := by
    rw [show k = (k - 1 - 0) + 1 by omega, Nat.mul_add, Nat.mul_one]; simp
  omega

end IndexCert
