# Paper 3: sets avoiding halved Fibonacci differences (draft 3, 2026-12-09)

Files: `paper.tex`, `paper.pdf` (15 pages). Code: `../code/cert.c` (our search, written from
Definition 10) and `../code/runs.txt` (all position-space runs quoted in Table 2). Lean: `../lean/`.
`checks/k6_own_encoding.py` and `.out`: an index-model encoding for K = 6 written for draft 2.

## Draft 3: what it contains
Where the Draft 2 notes below conflict with this section, Draft 3 holds.
1. **Lean-certified upper bounds for K = 5..8** (Theorem 1 for K = 5 and Theorem 2) and for **steps 1–7 of the Fibonacci staircase** (Theorem 3, 3 ≤ F < 46368). For K = 5..8 and steps 5–7 these come from the propagation certificates of **Section 5.4** ("Certificates by propagation", Table 4), checked in Lean by a checker proved correct there, with the excess constants Ψ₅ = 279, Ψ₆ = 1490, Ψ₇ = 7599 proved depth by depth; K ≤ 4 and steps 1–4 come from the position-space searches, also run in Lean. The solver runs of Table 3 are kept for the record only.
2. **Step 8 of the staircase** (Computational claim 4, 46368 ≤ F < 196418): the lower bound is proved; the upper bound is still a single CP-SAT run. Propagation with probing reaches a non-empty fixed point there.
3. **Srivastava's bound μ(Fib) ≤ 1/(2φ²)** enters Theorem 5 (μ(𝒢) = φ⁻²) as a named hypothesis, in the paper and in Lean; we have read only the abstract of [Sri26].
4. 2026-12-09 corrections: the "What the solver runs alone establish" list now says what K = 6 and K = 8 would be on the solver runs alone and that the certificates make them theorems, and that steps 6 and 7 are certified and step 8 is not. **[FQ25] now has its author and pages**, verified on Crossref (doi:10.1080/00150517.2025.2503249): Anshika Srivastava, Fibonacci Quart. 63(2) (2025), 456–468. Same author as [Sri26] (Crossref, same name and affiliation, IIT Patna), a different paper. Still not read by us.

## Draft 2 (2026-12-08, afternoon): what changed
Sources: notes 205, 208, 209; `../../reports/review-note209-2026-12-08.md`; monitor reports 0445, 0635, 0720, 0935.
1. **Results table** (Table 1) with the status of every value. New: μ(𝒢₆) = 494/1293 (Theorem 2, computer-assisted, no certificate), μ(𝒢₇) = 123/322 and μ(𝒢₈) = 8856/23185 (Computational claim 3), staircase step 6 = 247/1293 (in Theorem 4) and steps 7, 8 = 2091/10948, 4428/23185 (Computational claim 5). Rotation rows for K = 6, 7, 8 added to Proposition 8 (K = 7 reduced to 123/322 mod 322; all residues rechecked).
2. **New Section 5, the certificate in index space**: index model (Definition 13), first-return lemma with full proof (cutting at first returns, then averaging over blocks; Lemma 14), bounded-excess lemma that justifies the solver constraints (Lemma 15, with the warning that a wrong constant could make a model infeasible wrongly), the O(N) prefix-min form, Table 3 of runs, and a plain statement of what is and is not established: no DRAT/LRAT/VIPR certificate for anything; SCIP ran in floating point; K = 7 depends on Ψ₄ = 50 and Ψ₅ = 31 (CP-SAT without constants: no answer in 2 h, `k7_pure.out`); K = 8 and Fib steps 7–8 are CP-SAT only.
3. **μ(𝒢) = φ⁻² is now Theorem 6**, with both halves written out. Lower bound: θ = φ⁻², F_nθ = F_{n−2} + ψⁿ (ψ = −1/φ; the brief wrote −ψⁿ, the sign is + with this ψ, checked numerically and by algebra), F_{3k−2} odd, so ‖G_kθ‖ = 1/2 − φ^{−3k}/2 ≥ φ⁻²; density by the telescoping count |B ∩ [0, N)| = 1 + ⌊(N−1)θ⌋ (no Weyl). Upper bound: 2B is Fib-free, plus Srivastava's μ(Fib) ≤ 1/(2φ²), which we know only from the open abstract (said in the text and the bibliography). The old "Corollary 3, assume …" and the conjecture μ(𝒢₆) = 494/1293 are gone. The text says the finite values are still new but no longer needed as upper bounds.
4. **Section 7.1 corrects "(A) is equivalent to (B) and stronger than Srivastava"**: (A) μ(𝒢_K) = κ_K for all K gives only μ(𝒢) = φ⁻²; only (B), the staircase for all K, would imply Srivastava's upper bound; B ⇒ A, the converse unknown. Both are stated as an open problem.
5. **Stale lines fixed**: Weyl removed; "Corollary 3 is not formalised" replaced by what `MuG.lean` checks (Section 8); the 10⁴² estimate now appears only as the reason position space fails.
6. **Prior work**: Liu–Robinson and Carraher et al. cited where relevant (Section 1.5). The 2025 Fibonacci Quarterly paper is cited by title, volume and issue only, as paywalled and unread, **without an author**, because the attribution "Srivastava" in draft 1 was never verified (review Q4). Its DOI and page numbers were dropped for the same reason. **Srivastava–Pandey–Prakash, Integers 17 (2017) #A48, removed** as instructed. Pandey 2013 given its volume and article number (J. Integer Seq. 16, Art. 13.1.7, from the 0445 monitor report). OR-Tools and SCIP added.
7. Provenance updated.

## Not verified by us in draft 2
- K = 7, K = 8 and Fib steps 7–8: not rerun (the monitors reran K ≤ 6 and Fib step 6 with their own CP-SAT encodings; draft 2 reran K = 6 only).
- Ψ₄ = 50 and Ψ₅ = 31: taken from the notes (two methods each per the 0635 monitor), not recomputed.
- The κ_K rotation formula for K ≤ 12 (review, exact arithmetic): quoted, not rerun.
- Line numbers in the `[src 205:…]` comments for the new material were read from note 205 as of 13:15 UTC and may be off by a few lines.

## Draft 1 notes (kept for the record)
Where these conflict with draft 2 above, draft 2 holds. In particular, the 2025 paper's author is unverified and the Integers 2017 paper is no longer cited. Theorem and section numbers below refer to draft 1.

### Source of each result
| Paper | Source (note:line) |
|---|---|
| G_k = F_{3k}/2, recurrence | 205:3 |
| Theorem 1, K = 4 | 205:6–8, 205:28–35 (rotation 28/73 by a fresh agent; hand proof; certificate 205:84) |
| Theorem 1, K = 5 | 205:20–21, 205:36, 205:79–85, 205:189–195 |
| Pattern c_K = round((G_K+1)/φ²) | 205:10–16 (post hoc, as the note says) |
| Theorem 2 (Fibonacci staircase) | 205:125–143, 205:153, 205:155–161 |
| Lemma 8 (certificate) | 205:65–68, 205:107–108, 205:167–172 |
| Section 4 reliability statements | 205:81–85, 205:173–178, 205:189–195 |
| Next case 494/1293, ~10^42 tree | 205:42–45, 205:104–106, 205:145–151 |
| Locking-lemma hand proof (mentioned, not reproduced) | 205:197–228 |

### Added in the write-up (marked `[ed]`)
1. **Corollary 3** (μ of the full sequence G_k is 1/φ²), derived from Srivastava's theorem as stated in the abstract of the 2026 paper (only its upper bound μ(ℱ) ≤ (3 − √5)/4 is used), plus an explicit rotation argument for the lower bound. 205:24 had this as a conjecture. Revised 2026-12-08 ~10:00 UTC to match `../lean/MuG.lean`: the density of the rotation set now comes from an exact telescoping count, |S ∩ [0, N)| = ⌊(N−1)/φ²⌋ + 1, instead of Weyl's theorem; ‖G_k/φ²‖ ≥ 1/φ² is derived from F_{n+1} − φF_n = ψⁿ.
2. The rotation table for K ≤ 3 (Proposition 5) and the doubling lemma written out (Lemma 6).
3. The proof of Lemma 8 is written as an induction on N − a; the notes give it in three bullet points (205:167–172).

### Checks by us
- All rotation lower bounds recomputed (residues in Proposition 5 and the K = 6 residues).
- Every search in Table 1 rerun with our own `cert.c`. The two large searches give no bad set with node counts 20,588,737,955 and 20,874,189,364, which equal the notes' counts (205:192–193) plus one for the root.
- New minimal values: Y = 72 for {1,4,17,72} (bad set at 71); Y = 17, 4, 1 for K = 3, 2, 1; Y = 3, 9, 35, 145 for the Fibonacci levels. For K = 5, a bad set exists at Y = 307; Y = 308, 309 were not decided (runs stopped after 60 s).
- Lean: certificate lemma, search correctness, and all small searches checked in the kernel (see `../lean/README.md`).
- Lean (`../lean/MuG.lean`): Corollary 3. Lower half fully checked (the rotation set avoids every G_k; its count on [0, N) is within 1 of N/φ²). Upper half: the doubling argument is checked; Srivastava's bound enters as a named hypothesis, not proved. Section 7 of the paper says this.

### Prior work and risk
- Srivastava, Fibonacci Quart. 63(2) (2025) 456–468, "Fractional chromatic numbers and chromatic numbers for the Fibonacci distance graphs": paywalled, not read. Since 1/μ is the fractional chromatic number, it may contain some values of Theorem 2. Under the user's rule (paywall-only = unpublished) this does not block, but the paper says so openly (Section 1.4).
- Srivastava, Fibonacci Quart. 2026, "Motzkin's maximal density problem with Fibonacci numbers": μ(ℱ) = (3 − √5)/4 per its abstract. Supersedes the bound μ(ℱ) ≤ 13/68 of the notes.
- Srivastava–Pandey–Prakash, Integers 17 (2017) #A48 (copy in the notes' `data/srivastava2017_fib.txt`): weighted Fibonacci sets; rotation lower bounds for {F_2, …, F_t} (Pandey 2013) weaker than ours; no μ values for 1,4,17,72 found there.
- The certificate is a variant of the discharging method of Carraher et al. (arXiv 1401.7183); the notes say so (205:117–122). We claim the values, not the method.

### Note 205 changed after the draft (read again 2026-12-08 03:31 UTC)
- The agent is still editing note 205 (last write 03:19 UTC; now 304 lines). All line numbers cited in `paper.tex` were re-checked against this version and still point to the right text.
- New since the draft: a window bound for K = 5, f₅(n) ≤ ⌊(13n + 52)/34⌋ (205:233–240); a finite model for K = 6 reported infeasible by CP-SAT at R = 28, which would give μ(𝒢₆) = 494/1293, marked "verification in progress" by the agent (205:270–280); the same route fails for K = 7 by 22 units (205:294–304).
- The paper now mentions this in one paragraph of Section 6 (after the conjecture), as reported and unchecked. If the agent's independent check confirms it, μ(𝒢₆) = 494/1293 could move from the conjecture into a theorem, after our own check.

### Before submission
0. Re-read note 205 once the agent stops; update Section 6 for the K = 6 result.
1. Read Srivastava 2025 and 2026 in full (library access).
2. Bibliography: volume/page data for Pandey 2013, Carraher et al. 2016 and Liu–Robinson 2019 to be completed from the DOIs.
3. Authorship: Claude as sole author, as instructed; most journals require a human author.
4. Add the Lean repository URL to Section 7.
