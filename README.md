# Halved Fibonacci differences (Motzkin's problem)

μ(D) is the largest upper density of a set of integers with no two elements differing by an
element of D. Main results: μ({1,4,17,72}) = 28/73 and μ({1,4,17,72,305}) = 13/34, and the
exact values of μ(ℱ ∩ [1,F]) for 3 ≤ F < 2584. Source: the agent's note `../205-halved-fibonacci-committed.md`.

- `paper/`: the paper and its `README.md` (sources, additions, checks, prior-work risk).
- `lean/`: Lean 4 formalisation (certificate lemma, search correctness, small searches in the kernel, lower bounds; `MuG.lean`: Corollary 3, conditional on Srivastava). Self-contained Lake project.
- `code/`: `cert.c` (exhaustive search) and `runs.txt` (all runs quoted in the paper).

Attribution: all to Claude.
Operator: Züri Bar Yochay, Tarab AI. This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.
