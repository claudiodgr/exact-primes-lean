/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
import ExactPrimes.Paper

/-!
# Recomputation of Table 3

This file is not part of the formalization. It runs Algorithm `B(n)` on the five bit lengths of
Table 3 of the paper and compares the result with the values reported there:

```
lake env lean Table3.lean
```

The command prints nothing when every row agrees with the paper, and reports an error on the
corresponding line otherwise. It takes about five minutes, almost all of them spent on the row
`n = 2048`.

For each row the following are checked:

* the output has exactly `n` bits;
* the number of steps (climb + landing) is the one of the column "Steps";
* the number of candidates examined is the one of the column "Candidates";
* every link of the certificate uses the witness base 2;
* the certificate is accepted by the verifier `verifyCert`.

These are evaluations, not theorems: they are carried out by the Lean evaluator rather than by
the kernel. What they establish for these five lengths is nevertheless backed by theorems: by
`verifyCert_sound`, a certificate accepted by `verifyCert` proves that the output is a prime of
exactly `n` bits, and by `BcertC_fst` the instrumented algorithm used here returns the same
result as `Bcert`.

The columns "Base trials" and "Mod. powers" of Table 3 are not compared, because they depend on
the presieve of the reference Python implementation, which is not part of the algorithm as
specified. The running times are not compared either.
-/

open ExactPrimes

/-- `table3Row n steps cands` checks one row of Table 3: `B(n)` returns a number of exactly `n`
bits, with a certificate of `steps` links, all with base 2, which is accepted by the verifier,
after examining `cands` candidates. -/
def table3Row (n steps cands : ℕ) : Bool :=
  match BcertC n with
  | (some (q, cert), c, _) =>
    Nat.size q == n && cert.length == steps && c == cands &&
      cert.all (fun link => link.2.2 == 2) && verifyCert n q cert
  | _ => false

-- Columns of Table 3: n, steps (climb + landing), candidates.
#guard table3Row 128 (10 + 1) 372
#guard table3Row 256 (32 + 1) 1422
#guard table3Row 512 (67 + 1) 5806
#guard table3Row 1024 (131 + 1) 21366
#guard table3Row 2048 (245 + 1) 74362
