/-!
# Definitions of the index-model checker

Only definitions, with no imports, so that the certificate files load quickly.  The soundness
proofs are in `IndexCert`.
-/

namespace IndexCert

/-! ### Domains of the index model -/

/-- Lower end of the domain of `x n`: `n`, and `⌈(p n - m)/c⌉` for each excess bound
`(p, c, m)` already proved. -/
def lo (SLs : List (Nat × Nat × Nat)) (n : Nat) : Nat :=
  SLs.foldl (fun acc t => max acc ((t.1 * n - t.2.2 + t.2.1 - 1) / t.2.1)) n

/-- The table of lower ends, packed in 20-bit fields: `lot T n` is field `n` of `T`. -/
def lot (T n : Nat) : Nat := (T >>> (n * 20)) % 2 ^ 20

/-- A finite check that the table `LOT` holds the lower ends `lo SLs n` for `n ≤ N`. -/
def lotOK (LOT : Nat) (SLs : List (Nat × Nat × Nat)) (N : Nat) : Bool :=
  (List.range (N + 1)).all fun n => lot LOT n == lo SLs n

/-- Upper end of the domain of `x n`: `C x n < P n`. -/
def hi (P C n : Nat) : Nat := (P * n - 1) / C

/-! ### The checker -/

/-- The set `D` as a bit mask. -/
def mask : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ d ||| mask ds

/-- Bit `k` of `M`. -/
def tb (M k : Nat) : Bool := Nat.beq ((M >>> k) % 2) 1

/-- Upper end of the domain of `x b` when `x N` is also capped by `CAP`. -/
def hiC (P C N CAP b : Nat) : Nat := cond (Nat.beq b N) (min (hi P C b) CAP) (hi P C b)

section checker
variable (DM : Nat) (P C N : Nat) (LOT : Nat) (CAP : Nat)

/-- `true` if `x a = va`, `x b = vb` is impossible in a node (`DM` is the mask of `D`). -/
def confl (a va b vb : Nat) : Bool :=
  cond (Nat.blt a b) (!(Nat.blt va vb && !tb DM (vb - va)))
    (cond (Nat.blt b a) (!(Nat.blt vb va && !tb DM (va - vb))) (!Nat.beq va vb))

/-- For the offsets `k < cnt`: bit `k` of `F` is set or `x b = lb + k` is incompatible with
`x a = va`. -/
def revLoop (a va b lb F : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (tb F k || confl DM a va b (lb + k)) && revLoop a va b lb F k

/-- Bits `0, …, cnt - 1` of `F` are set. -/
def wipeLoop (F : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => tb F k && wipeLoop F k

/-- Every value of `x b` in its domain is eliminated in `E` or incompatible with
`x a = lot a + o`. -/
def revOK (E a o b : Nat) : Bool :=
  revLoop DM a (lot LOT a + o) b (lot LOT b) (E >>> (b * 16)) (hiC P C N CAP b + 1 - lot LOT b)

/-- Every value of `x c` in its domain is eliminated in `E`. -/
def wiped (E c : Nat) : Bool :=
  wipeLoop (E >>> (c * 16)) (hiC P C N CAP c + 1 - lot LOT c)

/-- All domains have at most 16 values. -/
def widthOK : Bool := (List.range (N + 1)).all fun n => decide (hi P C n < lot LOT n + 16)

/-- The checker.  `E` is the set of eliminated (index, offset) pairs, bit `16 n + o` standing
for `x n = lo n + o`; the stack holds, for each open probe `x n = lo n + o`, the state before
the probe.  Instructions: `4 ((16 a + o) 2^16 + b)` eliminates `x a = lo a + o` by arc
consistency against `x b`; `4 (16 n + o) + 1` opens a probe; `4 c + 2` closes the innermost
probe (or, with no probe open, ends the proof) by a wipe-out of the domain of `x c`. -/
def go : List Nat → Nat → List (Nat × Nat × Nat) → Bool
  | [], _, _ => false
  | i :: is, E, st =>
    if i % 4 = 0 then
      let a := i / 4 / 65536 / 16
      let o := i / 4 / 65536 % 16
      let b := i / 4 % 65536
      if decide (a ≤ N) && decide (b ≤ N) && revOK DM P C N LOT CAP E a o b then
        go is (E ||| 2 ^ (a * 16 + o)) st
      else false
    else if i % 4 = 1 then
      let n := i / 4 / 16
      let o := i / 4 % 16
      go is (E ||| (65535 - 2 ^ o) * 2 ^ (n * 16)) ((E, n, o) :: st)
    else if i % 4 = 2 then
      let c := i / 4
      if decide (c ≤ N) && wiped P C N LOT CAP E c then
        match st with
        | [] => true
        | (E', n, o) :: st' => go is (E' ||| 2 ^ (n * 16 + o)) st'
      else false
    else false

/-- The checker on a piece of a certificate: returns the state after the piece, or `none` if a
step fails.  A piece never ends the proof (closing a probe with no probe open fails). -/
def run : List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
  | [], E, st => some (E, st)
  | i :: is, E, st =>
    if i % 4 = 0 then
      let a := i / 4 / 65536 / 16
      let o := i / 4 / 65536 % 16
      let b := i / 4 % 65536
      if decide (a ≤ N) && decide (b ≤ N) && revOK DM P C N LOT CAP E a o b then
        run is (E ||| 2 ^ (a * 16 + o)) st
      else none
    else if i % 4 = 1 then
      let n := i / 4 / 16
      let o := i / 4 % 16
      run is (E ||| (65535 - 2 ^ o) * 2 ^ (n * 16)) ((E, n, o) :: st)
    else if i % 4 = 2 then
      let c := i / 4
      if decide (c ≤ N) && wiped P C N LOT CAP E c then
        match st with
        | [] => none
        | (E', n, o) :: st' => run is (E' ||| 2 ^ (n * 16 + o)) st'
      else none
    else none

end checker

end IndexCert
