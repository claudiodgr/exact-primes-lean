/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Seed

/-!
# Algorithm `B(n)` (Section 3.3) as an executable Lean function

A faithful transcription of Steps 2–4 of the algorithm, for `n ≥ 127`:

* `D n = 2 n² (n² + 1)`, `L n = ⌈2^(n-2) / D n⌉`;
* Phase 1 (`climb`): while `p < L`, with `m = bit p`, try `k = 1, …, m²` with the bases
  `{2, 3, 5}` and move to the first certified `N = 2kp + 1`;
* Phase 2 (`landing`): `k_min = ⌈2^(n-2) / p⌉`, `k_max = min (⌊(2^(n-1) - 1) / p⌋) (k_min + m²)`,
  bases `{2, …, 23}`.

All searches are bounded, so the function is total and returns `none` when a search fails.
Hypothesis `H_seed` serves exactly to rule this case out.
-/

@[expose] public section

namespace ExactPrimes

/-- The three bases of the climb phase. -/
def B3 : List ℕ := [2, 3, 5]

/-- The nine bases of the landing phase (all primes `≤ 23`). -/
def B9 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Bit length: `bit p = ⌊log₂ p⌋ + 1`. -/
abbrev bit (p : ℕ) : ℕ := Nat.size p

/-- The first base in the list that certifies the candidate `2kp + 1`, that is, that passes
test (2.2). As in the paper, the algorithm does not check `2k < p`: that this always holds is
proved separately. -/
def findBase (bases : List ℕ) (p k : ℕ) : Option ℕ :=
  bases.find? (fun a => cert22 p k a)

/-- Scan of `c` consecutive multipliers starting from `lo`, in increasing order: returns the
first certified pair `(k, a)`. -/
def scan (bases : List ℕ) (p : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0 => none
  | lo, c + 1 =>
    match findBase bases p lo with
    | some a => some (lo, a)
    | none => scan bases p (lo + 1) c

/-- `D = 2 n² (n² + 1)`. -/
def D (n : ℕ) : ℕ := 2 * n ^ 2 * (n ^ 2 + 1)

/-- `L = ⌈2^(n-2) / D⌉`. -/
def L (n : ℕ) : ℕ := (2 ^ (n - 2) + D n - 1) / D n

/-- Phase 1. The first argument bounds the number of steps (`n` suffice, since each step adds
at least one bit). Returns the last prime and the chain of triples `(p, k, a)`. -/
def climb (Lb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ))
  | 0, _, _ => none
  | fuel + 1, p, acc =>
    if Lb ≤ p then some (p, acc.reverse)
    else
      match scan B3 p 1 (bit p ^ 2) with
      | some (k, a) => climb Lb fuel (2 * k * p + 1) ((p, k, a) :: acc)
      | none => none

/-- Phase 2: exact landing on `n` bits starting from `p`. -/
def landing (n p : ℕ) : Option (ℕ × ℕ) :=
  let kmin := (2 ^ (n - 2) + p - 1) / p
  let kmax := min ((2 ^ (n - 1) - 1) / p) (kmin + bit p ^ 2)
  scan B9 p kmin (kmax + 1 - kmin)

/-- The full output of `B(n)` for `n ≥ 127`: the prime `q` and the certificate (the chain of
triples `(p, k, a)`, landing step included). -/
def Bcert (n : ℕ) : Option (ℕ × List (ℕ × ℕ × ℕ)) :=
  match climb (L n) n seed [] with
  | none => none
  | some (p, chain) =>
    match landing n p with
    | none => none
    | some (k, a) => some (2 * k * p + 1, chain ++ [(p, k, a)])

/-- The prime returned by Steps 2–4 (regime `n ≥ 127`). The full algorithm `B`, with the table
for `2 ≤ n ≤ 126`, is defined in `SmallTable.lean`. -/
def Blarge (n : ℕ) : Option ℕ := (Bcert n).map Prod.fst

end ExactPrimes
