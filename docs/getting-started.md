# Getting started

This guide explains how to check the formalization on your own computer and how to read it. It
assumes no prior experience with Lean.

A formalization consists of statements and proofs written in a language that a small trusted
program, the Lean *kernel*, can check step by step. *Building* the project means running that
check.

## Contents

1. [Prerequisites](#1-prerequisites)
2. [Obtaining and building the project](#2-obtaining-and-building-the-project)
3. [Reading the development in VS Code](#3-reading-the-development-in-vs-code)
4. [A guided tour](#4-a-guided-tour)
5. [Reading a Lean statement](#5-reading-a-lean-statement)
6. [What is verified](#6-what-is-verified)
7. [Troubleshooting](#7-troubleshooting)

## 1. Prerequisites

- **Git.** `git --version` should print a version number.
- **Lean 4.** The recommended installation is through [Visual Studio Code](https://code.visualstudio.com)
  and its *Lean 4* extension, whose setup guide installs everything else; see
  <https://lean-lang.org/install/>. After the installation, `elan --version` should print a
  version number in a new terminal.
- **Disk space.** About 10 GB, most of it for the precompiled Mathlib library.

No specific version of Lean needs to be installed by hand: the project pins Lean `v4.36.0` in the
file `lean-toolchain`, and the correct version is downloaded automatically.

## 2. Obtaining and building the project

Run the following commands in a terminal.

```bash
git clone https://github.com/claudiodgr/exact-primes-lean.git
cd exact-primes-lean
lake exe cache get
lake build
```

- `lake exe cache get` downloads the precompiled Mathlib library (several thousand files). It
  reports its progress, ends with a line such as `Decompressed 9117 file(s)`, and needs to be
  run only once.
- `lake build` checks the whole development. It takes about two minutes; most of the time is
  spent rechecking the table of 125 primes.

A successful build shows three things:

1. the result of the axiom audit,

   ```
   Axiom audit: 589 declarations checked, all depending only on propext, Classical.choice, Quot.sound.
   ```

2. one line for each statement of the paper, such as

   ```
   'ExactPrimes.Paper.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

3. the final line `Build completed successfully`, with no warnings and no errors.

This means that the Lean kernel, on your machine, has rechecked every step of every proof, and
that no proof is incomplete.

Two cautions:

- do not run `lake update`: it would change the pinned version of Mathlib;
- if the build starts compiling Mathlib itself (thousands of files, several hours), interrupt it
  with `Ctrl+C` and run `lake exe cache get` again.

## 3. Reading the development in VS Code

Open the folder `exact-primes-lean` in VS Code (*File → Open Folder*), then open
`ExactPrimes/Paper.lean`. The *Lean Infoview* panel appears on the right; if it does not, open
the command palette (`Ctrl+Shift+P`, or `Cmd+Shift+P` on macOS) and run
*Lean 4: Infoview: Toggle Infoview*. Opening a file for the first time may take up to a minute.

| Signal | Meaning |
|---|---|
| Orange bar in the left margin | Lean is still checking those lines |
| No underlining, bar gone | The file is verified |
| Yellow underlining | A warning (none is expected in this project) |
| Red underlining | An error: the proof is not accepted |

Three useful gestures:

- **cursor on a line of a proof:** the Infoview shows the available hypotheses and, after the
  symbol `⊢`, what remains to be proved at that point;
- **mouse over a name:** its statement is displayed;
- **`Ctrl`+click (`Cmd`+click on macOS) on a name:** jumps to its definition, also inside
  Mathlib.

## 4. A guided tour

### The statements of the paper

`ExactPrimes/Paper.lean` is the central file. It contains the statements of the paper one by
one, with the same numbering: `lemma1`, `remark1`, `lemma2`, `remark2a`, `remark2b`,
`corollary1_part1`, `corollary1_part2`, `hypothesis1_iff`, `remark3`, `theorem1`, `eq_4_1`,
`eq_4_2`, `eq_4_3`, and so on. Comparing this file with the PDF of the paper shows that Lean
proves what the paper states. The proofs in this file are short, because they refer to the other
files, where the actual work is done.

### The axiom audit

In `ExactPrimes/Audit.lean`, place the cursor on the line `run_cmd do`: the Infoview shows the
result of the audit over the whole project. Further down, each line `#print axioms …` shows the
axioms on which one statement of the paper depends. An incomplete proof would appear here as
`sorryAx` and would make the build fail.

### Running the algorithm

`Demo.lean`, in the root folder, is a scratch file. Place the cursor on a line starting with
`#eval` and read the result in the Infoview.

| Command | Result |
|---|---|
| `#eval B 64` | `some 9223372646902029691`, the value `q(64)` of the paper |
| `#eval B 128` | `some 170141426337963142862402703992910670807`, the value `q(128)` |
| `#eval (B 200).map Nat.size` | `some 200`: the result has exactly 200 bits |
| `#eval Bcert 128` | the prime and its certificate, a chain of triples `(p, k, a)` |
| `#eval (Bcert 256).map (fun x => x.2.length)` | `some 33`: the 32 + 1 steps of Table 3 |
| `#eval candidates 128` | `372`: the candidates of Table 3 |
| `#eval cert22 430089224920139 832 2` | `false`: the test fails with base 2 |
| `#eval cert22 430089224920139 832 3` | `true`: it succeeds with base 3 |

The file can be edited freely, for instance to evaluate `B 300`. A length of 1024 bits takes
about fifteen seconds, and a length of 2048 bits a few minutes.

`Table3.lean`, also in the root folder, recomputes the five rows of Table 3 of the paper
(`n = 128, 256, 512, 1024, 2048`) and compares the numbers of steps and of candidates with the
published values. Run it from the terminal:

```bash
lake env lean Table3.lean
```

It prints nothing if every row agrees and takes about five minutes, almost all of them spent on
the row `n = 2048`.

### The proofs

The files follow the order of the paper.

1. **`Pocklington.lean`: Lemma 2.** `prime_of_pocklington` is the soundness direction,
   `exists_witness` the completeness direction.
2. **`SmoothCount.lean` and `Thresholds.lean`: Lemma 1 and Corollary 1.** `threshold_B3` and
   `threshold_B9` are the thresholds `m ≥ 45` and `n ≥ 127`.
3. **`Seed.lean`: the seed.** `seedChain` is the chain of Section 3.1; `seed_prime` states that
   `p₀` is prime. Changing one multiplier in `seedChain` makes `seedChain_end` fail, since the
   chain no longer reaches `p₀`.
4. **`Hypothesis.lean`: the hypothesis.** `HSeed` is the hypothesis of the paper; `not_HAP` is
   the theorem that its unrestricted form is false (`p = 5`, `X = 331`).
5. **`Algorithm.lean` and `SmallTable.lean`: Algorithm `B(n)`.** `climb` is Phase 1 and `landing`
   is Phase 2, used for `n ≥ 127`. `SmallTable.lean` contains the table for `2 ≤ n ≤ 126` (the
   numbers are in `SmallTableData.lean`) and the definition of `B`.
6. **`Soundness.lean`: the verifier.** `verifyCert` checks a certificate; `verifyCert_sound`
   states that an accepted number is a prime of exactly `n` bits, without any hypothesis.
7. **`Completeness.lean`: Steps 1–4 of Theorem 1.** `exists_link_B3` (Step 2), `climb_complete`
   (Step 3), `landing_complete` (Step 4), `B_complete` (conclusion). Their first hypothesis,
   `(h : HSeed)`, is how Lean writes "assuming `H_seed`".
8. **`Counts.lean`: Step 5.** `candidates_lt` (fewer than `n³` candidates) and `modPowers_le`
   (at most `3n³ + 9n²` modular exponentiations).
9. **`Main.lean`: Theorem 1.** `main_theorem` combines soundness and termination.

## 5. Reading a Lean statement

A theorem has the form

```
theorem name (hypotheses…) : conclusion := proof
```

Lean guarantees that the proof establishes exactly the statement `(hypotheses…) : conclusion`.
That the statement expresses what the paper means is the one thing that must be checked by a
person; this is the purpose of `Paper.lean`.

For example:

```lean
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

reads: *assuming `H_seed`* (`h : HSeed`), *for every natural number `n`* (`{n : ℕ}`) *with
`n ≥ 2`* (`hn : 2 ≤ n`), *there exists `q` such that* (`∃ q,`) *the algorithm returns `q`*
(`B n = some q`) *and* (`∧`) *`q` is prime and `2^(n-1) ≤ q < 2^n`*.

| Lean | Meaning |
|---|---|
| `(hp : p.Prime)` | hypothesis named `hp`: `p` is prime |
| `(h : HSeed)` | hypothesis: `H_seed` holds |
| `(_hodd : Odd p)` | hypothesis present in the statement but not used in the proof |
| `a ^ (2 * k * p) ≡ 1 [MOD N]` | `a^(2kp) ≡ 1 (mod N)` |
| `Nat.gcd x N = 1` | `gcd(x, N) = 1` |
| `∀`, `∃`, `→`, `↔`, `∧`, `¬` | for all, there exists, implies, if and only if, and, not |
| `ℕ`, `ℝ`, `(p : ℝ)` | natural numbers, real numbers, `p` regarded as a real number |
| `Real.log`, `Real.logb 2 p` | `ln`, `log₂ p` |
| `Nat.size p` (also `bit p`) | number of bits of `p` |
| `⌊X⌋₊`, `⌈X⌉₊` | floor and ceiling of `X` |
| `s.card`, `∏ r ∈ s, f r`, `∑ m ∈ s, f m` | cardinality of `s`, product and sum over `s` |
| `Nat.primesBelow (b + 1)` | the set of primes `≤ b` |
| `Psi Y b` | `Ψ(Y, b)` |
| `B n = some q` / `B n = none` | the algorithm returns `q` / a search failed |
| `sorry` | a missing proof (none occurs in this project) |
| `by decide +kernel` | the Lean kernel evaluates the computation and checks its outcome |

## 6. What is verified

- **Verified by Lean:** Lemma 1, Remark 1, Lemma 2, Remark 2, Corollary 1, the seed and its
  chain, Remark 3, the table for `2 ≤ n ≤ 126`, Theorem 1 (assuming `H_seed`, for every `n ≥ 2`
  the algorithm returns a prime of exactly `n` bits with its certificate), the unconditional
  verification of certificates, the counts, the length of the certificate, equations (4.1)–(4.3),
  the values `q(64)` and `q(128)`, and all lengths from 2 to 140 without `H_seed`.
- **Recomputed by evaluation, not proved:** rows 256–2048 of Table 3 (steps and candidates),
  in `Table3.lean`.
- **Assumed:** `H_seed`, exactly as in the paper.
- **Not formalized:** the running times in bit operations, the experimental data, Table 1 and
  Section 6.

The complete list, with the Lean names, is in the [README](../README.md).

## 7. Troubleshooting

| Symptom | Remedy |
|---|---|
| `lake: command not found` | Close and reopen the terminal (or VS Code) after installing Lean |
| The build starts compiling Mathlib | Interrupt with `Ctrl+C`, run `lake exe cache get`, then `lake build` |
| Errors after updating the repository | Run `lake exe cache get`, then `lake build` |
| The build seems to stall on `SmallTable` | This is expected: the 125 primes are being rechecked; wait a minute or two |
| The Infoview does not respond | Run *Lean 4: Server: Restart File* from the command palette |
| A file shows errors after local edits | `git restore .` discards all uncommitted changes |
