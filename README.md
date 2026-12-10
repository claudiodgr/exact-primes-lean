# exact-primes-lean

[![CI](https://github.com/claudiodgr/exact-primes-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/claudiodgr/exact-primes-lean/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25062108.svg)](https://doi.org/10.5281/zenodo.25062108)

A Lean 4 formalization of

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or
> GRH*, preprint, version 1.0, Zenodo, 2026.
> DOI: [10.5281/zenodo.24988586](https://doi.org/10.5281/zenodo.24988586).

The paper presents a conditional deterministic algorithm `B(n)` which, given an integer `n ≥ 2`,
outputs a prime of exactly `n` bits together with a short primality certificate. This repository
contains a machine-checked proof, in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4), of the results of Sections 2–5 of the
paper: Lemma 1, Lemma 2, Corollary 1, Theorem 1 and the certificate verifier.

The only mathematical assumption is Hypothesis `H_seed` of the paper. The development contains no
`sorry` and no `native_decide`, and depends only on the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`).

## Contents

- [Main result](#main-result)
- [Summary of results](#summary-of-results)
- [Correspondence with the paper](#correspondence-with-the-paper)
- [Scope and limitations](#scope-and-limitations)
- [Executable algorithm](#executable-algorithm)
- [Building the project](#building-the-project)
- [Repository structure](#repository-structure)
- [Formalization notes](#formalization-notes)
- [Notes on the proofs](#notes-on-the-proofs)
- [Verification](#verification)
- [Further work](#further-work)
- [Citation](#citation)
- [Authors and license](#authors-and-license)
- [Acknowledgments](#acknowledgments)
- [References](#references)

## Main result

```lean
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

Assuming `H_seed`, for every integer `n ≥ 2` the algorithm `B(n)` terminates and returns a prime
`q` with `2^(n-1) ≤ q < 2^n`. The statement is in
[`ExactPrimes/Paper.lean`](ExactPrimes/Paper.lean), which collects all the statements of the paper
with their original numbering.

## Summary of results

| Statement | Status |
|---|---|
| If `B(n)` returns a number, that number is a prime of exactly `n` bits | Proved unconditionally (`B_sound`) |
| `B(n)` returns a number for every `n ≥ 2` | Proved assuming `H_seed` (`Paper.theorem1`); proved unconditionally for `2 ≤ n ≤ 140` (`Paper.section5_all_lengths`) |
| If the verifier accepts a certificate, the certified number is a prime of exactly `n` bits | Proved unconditionally (`Paper.theorem1_verification`) |
| `H_seed` holds | Not proved: it is the hypothesis of the paper |

Throughout this document, *unconditionally* means that the proof does not use `H_seed`; each
statement still carries its own explicit conditions, such as `n ≥ 127`.

In summary, everything the paper proves is proved in Lean, and what the paper assumes (`H_seed`)
remains an assumption.

## Correspondence with the paper

All statements below are proved, except `H_seed`, which is the hypothesis. The Lean names refer
to the namespace `ExactPrimes.Paper`.

| Paper | Lean | Remarks |
|---|---|---|
| Definition of `Ψ(Y, b)` | `psi_def` | Integers `1 ≤ m ≤ Y` with all prime factors `≤ b` |
| Lemma 1, equation (2.1) | `lemma1` | Every real `X > 1`, with `⌈X⌉ - 1` |
| Lemma 1, integer case | `lemma1_integer` | Every integer `X ≥ 2` |
| Remark 1 | `remark1` | The example `X = 5/2`, `b = 2` |
| Lemma 2, test (2.2) | `lemma2` | Equivalence, with all the hypotheses of the text |
| Remark 2(a) | `remark2a` | `p` odd, `k ≤ 2p` |
| Remark 2(b) | `remark2b` | `p = 7`, `k = 2`, `N = 29`, base 17 |
| Corollary 1(1) | `corollary1_part1` | `m ≥ 45` |
| Corollary 1(2) | `corollary1_part2` | `n ≥ 127` |
| Section 3.1, the seed `p₀` | `seed_facts` | Value, 48 bits, primality |
| Section 3.1, the chain from 2 to `p₀` | `seed_chain`, `seed_chain_certified` | 15 multipliers, each minimal; 14 links certified with base 2 |
| Hypothesis 1 (`H_seed`) | `hypothesis1_iff` | The hypothesis written out in full (assumed, not proved) |
| Remark 3 | `remark3` | The unrestricted form is false: `p = 5`, `X = 331` |
| Section 3.3, table for `2 ≤ n ≤ 126` | `table_facts` | 125 primes of exactly `n` bits, produced by the reference rule |
| Theorem 1, main statement | `theorem1` | Every `n ≥ 2`, assuming `H_seed` |
| Theorem 1, primality certificate | `theorem1_certificate` | The output passes the verifier |
| Theorem 1, length of the certificate | `theorem1_certificate_length` | At most `n - 48` triples; unconditional |
| Theorem 1, verification of the certificate | `theorem1_verification` | Unconditional |
| Theorem 1, fewer than `n³` candidates and at most `3n³ + 9n²` modular exponentiations | `theorem1_counts` | Unconditional |
| Theorem 1, all candidates are `< 2^n` | `theorem1_candidates_lt` | Phase 1 and Phase 2 |
| Equations (4.1), (4.2), (4.3) | `eq_4_1`, `eq_4_2`, `eq_4_3` | |
| Section 5, `q(64)` and `q(128)` | `section5_values` | Recomputed by the Lean kernel |
| Table 3, row `n = 128` | `table3_128` | 10 + 1 steps, 372 candidates, base 2 on every link |
| Section 5, all lengths `2 ≤ n ≤ 140` | `section5_all_lengths` | A prime of exactly `n` bits; unconditional |
| Section 5, certificates for `127 ≤ n ≤ 140` | `section5_certificates` | They pass the verifier; base 2 on every link |
| Section 5, example requiring base 3 | `section5_base3` | `p` of 49 bits, `k = 832 ≤ 49²` |

## Scope and limitations

The following parts of the paper are outside the formalization.

- **Hypothesis `H_seed`.** It remains an assumption, as in the paper. Consequently, termination
  of `B(n)` for every `n` is proved only under `H_seed`; it is proved unconditionally for
  `2 ≤ n ≤ 140`.
- **Bit complexity.** The bounds `O(n⁴ M(n))` for generation and `O(n² M(n))` for verification
  are not formalized, since Mathlib provides no cost model for multiple-precision arithmetic.
  The counts of candidates and modular exponentiations are formalized; the running times are
  not.
- **Approximate values and numerical censuses** in Remark 3 and Section 5 (percentages, running
  times, the generated lengths beyond 140). These are external computations. Rows 256–2048 of
  Table 3 are reproduced by evaluation rather than proved (see
  [Executable algorithm](#executable-algorithm)). The column "Base trials" of Table 3 depends
  on the presieve of the reference Python implementation, which is not part of the algorithm as
  specified; the bound `3n³ + 9n²` is proved for the algorithm as specified.
- **Table 1** (exact thresholds for `Ψ`).
- **Section 6** (the smooth-multiplier precursor family): heuristics, experiments and an
  asymptotic statement relying on the Chebotarev density theorem, which is not available in
  Mathlib.

## Executable algorithm

`B` is an executable Lean function, and so is the certificate verifier `verifyCert`. The file
[`Demo.lean`](Demo.lean) contains ready-made commands, for example:

```lean
#eval B 128            -- some 170141426337963142862402703992910670807
#eval Bcert 128        -- the prime together with its certificate
#eval candidates 128   -- 372
```

The file [`Table3.lean`](Table3.lean) recomputes all five rows of Table 3 by evaluation. For
`n = 128, 256, 512, 1024, 2048` the numbers of steps (10 + 1, 32 + 1, 67 + 1, 131 + 1, 245 + 1)
and of candidates (372, 1422, 5806, 21366, 74362) agree with the paper, base 2 is used on every
link, the output has exactly `n` bits, and the verifier accepts the certificate:

```bash
lake env lean Table3.lean   # prints nothing if every row agrees (about five minutes)
```

These are evaluations, not theorems; only the row `n = 128` is also proved, as `table3_128`.

## Building the project

Requirements: [Lean 4](https://lean-lang.org/install/) (the toolchain `v4.36.0` is selected
automatically from `lean-toolchain`) and about 10 GB of free disk space for the precompiled
Mathlib (`v4.36.0`).

```bash
git clone https://github.com/claudiodgr/exact-primes-lean.git
cd exact-primes-lean
lake exe cache get   # download the precompiled Mathlib (once)
lake build           # check the whole development (about two minutes)
```

A successful build ends with `Build completed successfully`, emits no warnings, and prints the
result of the axiom audit:

```
Axiom audit: 589 declarations checked, all depending only on propext, Classical.choice, Quot.sound.
```

A step-by-step guide for readers who are new to Lean, including how to read the statements and
inspect the proofs in VS Code, is in [`docs/getting-started.md`](docs/getting-started.md).

## Repository structure

```
ExactPrimes/
  Paper.lean          the statements of the paper, numbered as in the PDF
  Audit.lean          axiom audit over the whole project

  Pocklington.lean    Lemma 2 (both directions), Remark 2(a)
  SmoothCount.lean    Ψ, Lemma 1
  Thresholds.lean     Corollary 1
  Seed.lean           test (2.2), chain certificates, the seed
  Hypothesis.lean     W, U, H_seed, the counterexample of Remark 3
  Algorithm.lean      B(n) for n ≥ 127: D, L, Phase 1 (climb), Phase 2 (landing)
  SmallTableData.lean the 125 primes of the table (generated data)
  SmallTable.lean     the table for 2 ≤ n ≤ 126, the reference rule, the definition of B
  Bounds.lean         inequalities on D and L, equation (4.1)
  Soundness.lean      certificate verifier; the output is always a prime of n bits
  Completeness.lean   Steps 1–4 of the proof of Theorem 1
  Main.lean           Theorem 1
  Counts.lean         candidates and modular exponentiations, equations (4.2) and (4.3)
  Examples.lean       values of Section 5, minimality of the seed multipliers
Demo.lean             commands for running the algorithm (not part of the formalization)
Table3.lean           recomputation of Table 3 by evaluation (not part of the formalization)
docs/
  getting-started.md  step-by-step guide to building and reading the development
```

## Formalization notes

The guiding principle is to *state the results as in the paper and to prove them with the most
convenient tools*. In `Paper.lean` every statement has the hypotheses and the conclusion of the
text; the proofs refer to internal lemmas, which are sometimes slightly more general. The points
at which the formal statement requires a choice are the following.

1. **`Ψ(Y, b)`** is `(Nat.smoothNumbersUpTo Y (b + 1)).card`. Mathlib counts integers whose prime
   factors are `< n`, so "`≤ b`" becomes "`< b + 1`". The theorem `psi_def` shows that this is
   the definition of the paper.
2. **Lemma 1** is stated as in the paper (`⌈X⌉ - 1`, real `X > 1`). The form with `⌊X⌋` is kept
   as an internal lemma (`simplex_bound`).
3. **Lemma 2** is stated as in the paper, as an equivalence. Three hypotheses of the text
   (`p` odd, `b` prime, `b < N`) appear in the statement but are not used in the proof.
4. **`H_seed`** is stated over the real numbers with `Real.logb 2`, as in the paper.
5. **`B(n)`** is a function returning `some q`, or `none` if a search fails. Since every Lean
   function must terminate, the loop "while `p < L`" of Phase 1 is bounded by `n` iterations.
   Theorem 1 proves that, under `H_seed`, the result is never `none`.
6. **The algorithm applies test (2.2) only**, as in the paper. The condition `2k < p` is not
   checked during generation: it is proved. It is checked by the certificate verifier, whose
   correctness must not depend on `H_seed`.
7. **Inequalities with fractional exponents** in (4.1) are stated over the integers by raising
   to the fourth power; for example, `log₂ D < n/4` becomes `D⁴ < 2^n`.
8. **The counts** are proved for an instrumented copy of the algorithm that additionally counts
   candidates and base trials; `BcertC_fst` proves that the copy returns exactly the same result.
   As in the paper, one base trial accounts for two modular exponentiations. For `n ≤ 126` the
   algorithm reads the table and examines no candidate, so the counts are stated for `n ≥ 127`.

Every file imports only the parts of Mathlib it needs and uses the Lean module system (`module`,
`public import`).

## Notes on the proofs

The statements are those of the paper. The proofs follow the same overall plan, namely the two
directions of Lemma 2 and the five steps of Theorem 1, but take a different route in three
places.

- **Lemma 1.** The proof is purely algebraic and uses no integrals: induction on the set of
  primes (`simplex_bound_finset`) and the inequality
  `L^(t+1) ≤ (t+1) c ∑_{j=0}^{⌊L/c⌋} (L - jc)^t` (`pow_succ_le_sum`), in place of the comparison
  between unit cubes and the volume of the simplex.
- **Corollary 1.** The logarithms are bounded by exact integer inequalities (`3^41 ≤ 2^65`,
  `5^31 ≤ 2^72`, `7^26 ≤ 2^73`, `11^37 ≤ 2^128`, `13^47 ≤ 2^174`, `17^34 ≤ 2^139`, `19^4 ≤ 2^17`,
  `23^21 ≤ 2^95`) rather than by decimal approximations. They are tight enough to give exactly
  the thresholds `45` and `127`.
- **Theorem 1, Steps 1 and 4.** The threshold inequalities are proved by induction on `n` instead
  of by a derivative argument, and the inequality `2^(n-1) ≤ U(p)` uses the estimate
  `log₂ p ≥ n/2 + 20` instead of `log₂ p > 3n/4 - 2`.

Two further remarks.

- **Use of `H_seed`.** For each prime `p`, the hypothesis is used only at `X = 2p` (climb) and at
  `X = 2^(n-1)` (landing).
- **The table.** The 125 primes are data. Lean rechecks their primality (by trial division up to
  24 bits; beyond that, by a Pocklington link from the entry of `⌊n/2⌋ + 2` bits) and rechecks
  that they are the ones produced by the reference rule of Section 3.3.

## Verification

- **Axiom audit.** At every build, [`ExactPrimes/Audit.lean`](ExactPrimes/Audit.lean) goes through
  all declarations of the project, private ones included, and makes the build fail if any of
  them depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. This rules
  out incomplete proofs (`sorry`) and `native_decide`.
- **Kernel-checked computation.** All numerical facts are established by proofs checked by the
  Lean kernel (kernel evaluation with `decide +kernel`, `norm_num`, and the `primality` tactic);
  the native compiler is never trusted.
- **Continuous integration.** Every push and pull request is built from scratch on GitHub
  Actions, which also runs `Demo.lean` and recomputes Table 3 with `Table3.lean`; the badge at
  the top of this page reports the result.
- **Statements.** That the formal statements faithfully express those of the paper cannot be
  checked by Lean. `Paper.lean` is written to make this comparison straightforward.

## Further work

- **Contribution to Mathlib.** The Pocklington criterion for `N = 2kp + 1` could become an
  additional certificate type for the `primality` tactic of Mathlib.
- **The parts listed under [Scope and limitations](#scope-and-limitations)**, in particular a
  formal treatment of the bit complexity.

## Citation

To cite the paper:

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or
> GRH*, preprint, version 1.0, Zenodo, 2026. https://doi.org/10.5281/zenodo.24988586

To cite this formalization:

> C. Di Grazia and R. Pillitteri, *exact-primes-lean: a Lean 4 formalization of "Deterministic
> Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or GRH"*, version 1.0.0, Zenodo,
> 2026. https://doi.org/10.5281/zenodo.25062109

The DOI above identifies version 1.0.0. The DOI
[10.5281/zenodo.25062108](https://doi.org/10.5281/zenodo.25062108) identifies all versions and
always resolves to the latest one. The same metadata is available in
[`CITATION.cff`](CITATION.cff) and through the "Cite this repository" button on GitHub.

## Authors and license

- **Claudio Di Grazia** ([@claudiodgr](https://github.com/claudiodgr)): Lean formalization.
- **Roberto Pillitteri** ([@robitec97](https://github.com/robitec97)): author of the paper.

The code and documentation in this repository are released under the MIT license, copyright 2026
Claudio Di Grazia and Roberto Pillitteri; see [`LICENSE`](LICENSE). The paper is not part of this
repository. Mathlib, on which the project depends, is distributed separately under the Apache 2.0
license.

## Acknowledgments

Claudio Di Grazia is sincerely grateful to Roberto Pillitteri for the opportunity to collaborate
with him on the formal verification of his theorem, and wishes to express his esteem for Roberto
and for the insight with which he conceived this idea, developed it into a paper, and saw it
through to a machine-checked verification in Lean.

Thanks are also due to the Lean and Mathlib communities, whose proof assistant and mathematical
library made this work possible.

The formalization was developed with the assistance of Claude (Anthropic). Its correctness does
not depend on the tools used to write it: every proof is checked by the Lean kernel.

## References

1. R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or
   GRH*, preprint, version 1.0, Zenodo, 2026. https://doi.org/10.5281/zenodo.24988586
2. S. V. Konyagin and C. Pomerance, *On primes recognizable in deterministic polynomial time*, in
   *The Mathematics of Paul Erdős I*, Springer, 1997, pp. 176–198.
3. L. de Moura and S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, in *Automated
   Deduction – CADE 28*, LNAI 12699, Springer, 2021, pp. 625–635.
   https://doi.org/10.1007/978-3-030-79876-5_37
4. The mathlib Community, *The Lean Mathematical Library*, in *Proceedings of the 9th ACM SIGPLAN
   International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 367–381.
   https://doi.org/10.1145/3372885.3373824
5. B. Mehta and K. Lau, *PrimeCert*: Pocklington primality certificates in Lean 4.
   https://github.com/b-mehta/PrimeCert (not a dependency of this project).
