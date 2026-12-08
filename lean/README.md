# Lean formalisation: sets avoiding the differences 1, 4, 17, 72, 305

Lean 4.36.0, Mathlib v4.36.0. Build: `lake exe cache get && lake build` (about 20 s after the
Mathlib cache is in place). Two files, `HalvedFib.lean` and `MuG.lean`. No `sorry`; the printed theorems
depend only on propext, Classical.choice and Quot.sound.

| Paper | Lean |
|---|---|
| Definition 7 (bad set) | `IsBad` |
| Lemma 8 (certificate) | `cert_block`, `cert_sound` |
| Section 4 (search is complete) | `ok` (the search), `ok_sound`, `no_bad_of_ok`, `upper_of_ok` |
| Searches with no bad set, run in the kernel | `search_G1` … `search_G4`, `search_Fib3`, `search_Fib8`, `search_Fib34`, `search_Fib144` (`decide +kernel`) |
| μ({1,4,17,72}) ≤ 28/73 | `G4_upper`: every D-free A has 73·|A∩[0,N)| ≤ 28·N + 73·73 |
| Lower bounds (Proposition 5) | `G1_lower` … `G5_lower` (rotation sets are D-free; exact count per period) |
| Theorem 2, upper bounds for F = 3, 8, 34, 144 | `Fib3_upper` … `Fib144_upper` |
| Theorem 2, lower bounds (doubled rotations) | `Fib_lower`, `Fib_lower_density` |
| μ({1,4,17,72,305}) ≤ 13/34 | `G5_upper_of_search`: conditional on the search (2·10¹⁰ nodes, not run in Lean) |
| μ(ℱ ∩ [1,610]) ≤ 13/68 | `Fib610_upper_of_search`: same |

## `MuG.lean`: Corollary 3, μ({G_k : k ≥ 1}) = φ⁻², with G_k = F_{3k}/2

Sets are subsets of ℤ; counts are on [0, N) as in the paper; `UpperDensityLE A c` is the
ε-form of limsup |A ∩ [0, N)|/N ≤ c.

| Statement | Lean |
|---|---|
| G_k = F_{3k}/2 is an integer; G = 1, 4, 17, 72, 305; G_{k+2} = 4G_{k+1} + G_k | `two_mul_G`, `G_values`, `G_rec` |
| F_n is even iff 3 ∣ n | `even_fib_iff` |
| A 𝒢-free ⇒ 2A Fibonacci-free | `fibFree_dbl` |
| \|2A ∩ [0, 2N)\| = \|A ∩ [0, N)\| | `cnt_dbl` |
| Bound c for Fibonacci-free sets ⇒ bound 2c for 𝒢-free sets | `upper_of_fib` |
| μ(𝒢) ≤ φ⁻², assuming Srivastava's upper bound | `muG_upper` (hypothesis `SrivastavaUpper`) |
| ‖G_k φ⁻²‖ ≥ φ⁻² for k ≥ 1 | `G_far` |
| S = {n : {nφ⁻²} < φ⁻²} is 𝒢-free | `S_GFree` |
| \|S ∩ [a, a−1+L]\| = ⌊(a−1+L)φ⁻²⌋ − ⌊(a−1)φ⁻²⌋ (exact) | `card_S_Icc` |
| \| \|S ∩ [0, N)\| − Nφ⁻² \| < 1, so \|S ∩ [0, N)\|/N → φ⁻² | `cnt_S`, `S_density` |
| Corollary 3, both halves | `muG_eq` (upper half conditional on `SrivastavaUpper`) |

Srivastava's theorem is not formalised. It enters only as the hypothesis `SrivastavaUpper`
(a `def`, not an `axiom`): every Fibonacci-free set of nonnegative integers has upper density
at most 1/(2φ²). Only this upper-bound half of his μ(Fib) = 1/(2φ²) is used.

No equidistribution theorem is used: n ∈ S exactly when ⌊nφ⁻²⌋ − ⌊(n−1)φ⁻²⌋ = 1, so the
count of S telescopes. This replaces the appeal to Weyl in the paper's proof of Corollary 3.
