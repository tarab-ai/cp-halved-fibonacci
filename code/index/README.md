# Certificates for the index model (paper Section 5.4)

These programs produce the certificates that `../../lean/Levels/` checks. Nothing here needs
to be trusted: Lean checks every certificate with a checker proved correct in
`../../lean/IndexCert.lean`.

| File | Purpose |
|---|---|
| `cert.c` | Revision (arc consistency) and probing on the index model to a fixed point; on a contradiction it writes the steps the contradiction uses (one per line). `gcc -O2 -o cert cert.c`. Arguments: `0 CAP P C N nD d… nSL (P' C' M')… outfile`; `CAP` > 0 adds the condition x_N ≤ (P·N − CAP)/C used for the capped refutations. Prints `INFEASIBLE …` or `CONSISTENT`. |
| `chain.py` | Levels with crude constants: `python3 chain.py G 8` and `python3 chain.py F 7` write `levels_G.json`, `levels_F.json` and `G1.cert` … |
| `exc.py` | Capped refutations proving the sharper constants: `python3 exc.py G 279 1490 7599` writes `exc_G.json` and `exc_G/`. |
| `mkspec.py` | Spec for a family with sharp constants, plus an optional final level: `python3 mkspec.py G '[1,4,17,72,305,1292,5473,23184]' 23185 8856 8857 G8.cert`. |
| `mkspec_crude.py` | Spec with crude constants only (used for F1–F7): `python3 mkspec_crude.py F`. |
| `conv.py`, `sim.py` | Encoding of the steps as numbers; a Python copy of the Lean checker used to cut certificates into pieces and record the states between them. |
| `genlean3.py` | Writes `../../lean/Levels/<tag>/` from a spec: `python3 genlean3.py spec_G.json` (set `LEVELS_OUT` to write elsewhere). |

Run everything from one working directory that contains the compiled `cert`.

Runs, 8 December 2026 (cloud container, 4 cores):

- G1–G8 refuted at N = 1, 2, 7, 28, 118, 495, 2092, 8857. Sharp constants Ψ5 = 279, Ψ6 = 1490,
  Ψ7 = 7599 (7, 40 and 150 capped depths). G8 refutes only with Ψ7 ≤ 7599.
- F1–F7 (ℱ ∩ [1, F] for F = 3, 8, 34, 144, 610, 2584, 10946) refuted at N = 1, 2, 7, 28, 118,
  496, 2093 with crude constants. Sharper constants 558, 2980, 15198 for F5–F7 were also
  obtained with `exc.py F 558 2980 15198`; they are not used in Lean.
- F8 (ℱ ∩ [1, 46368], 8856/46370, N = 8860), with the sharper F5–F7 constants: `CONSISTENT`
  (fixed point after about 540,000 probes, no contradiction). No certificate for staircase
  step 8.
