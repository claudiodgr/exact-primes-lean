/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Completeness

/-!
# Theorem 1

* `B_sound` (`Soundness.lean`): the output of `B n` is always a prime of exactly `n` bits,
  unconditionally.
* `B_complete` (`Completeness.lean`): under `H_seed`, the algorithm does not fail for any
  `n ≥ 2`.
* `main_theorem`: the two statements combined.
-/

@[expose] public section

namespace ExactPrimes

/-- **Theorem 1.** Under `H_seed`, for every `n ≥ 2`, Algorithm `B(n)` returns a prime `q`
with `2^(n-1) ≤ q < 2^n`. -/
theorem main_theorem (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  obtain ⟨q, hq⟩ := B_complete h hn
  exact ⟨q, hq, B_sound hn hq⟩

end ExactPrimes
