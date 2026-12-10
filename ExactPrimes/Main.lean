module

public import ExactPrimes.Completeness

/-!
# Teorema 1 del paper

* `B_sound` (`Soundness.lean`): l'uscita di `B n` è sempre un primo di esattamente `n` bit,
  senza usare `H_seed`.
* `B_complete` (`Completeness.lean`): sotto `H_seed`, per ogni `n ≥ 2` l'algoritmo non fallisce.
* `main_theorem`: le due cose insieme.
-/

@[expose] public section

namespace ExactPrimes

/-- **Teorema 1.** Sotto `H_seed`, per ogni `n ≥ 2` l'algoritmo `B(n)` restituisce un primo
`q` con `2^(n-1) ≤ q < 2^n`. -/
theorem main_theorem (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  obtain ⟨q, hq⟩ := B_complete h hn
  exact ⟨q, hq, B_sound hn hq⟩

end ExactPrimes
