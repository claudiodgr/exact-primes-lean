import Mathlib
import ExactPrimes.Soundness
import ExactPrimes.Hypothesis
import ExactPrimes.Thresholds

/-!
# Teorema 1 del paper

* `B_sound` (in `Soundness.lean`, **dimostrato**): l'uscita di `B n` è sempre un primo di
  esattamente `n` bit, senza ipotesi.
* `B_complete` (**da dimostrare**, tappa M4): sotto `H_seed`, per `n ≥ 127` l'algoritmo non
  fallisce mai. È qui che entrano Lemma 2 (completezza), Corollario 1 e i passi 1–4 della
  dimostrazione del paper.
* `main_theorem`: le due cose insieme.
-/

namespace ExactPrimes

/-- **Teorema 1, terminazione (condizionata a `H_seed`).** -/
theorem B_complete (h : HSeed) {n : ℕ} (hn : 127 ≤ n) : ∃ q, B n = some q := by
  sorry

/-- **Teorema 1.** Sotto `H_seed`, per ogni `n ≥ 127` l'algoritmo `B(n)` restituisce un primo
`q` con `2^(n-1) ≤ q < 2^n`. -/
theorem main_theorem (h : HSeed) {n : ℕ} (hn : 127 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  obtain ⟨q, hq⟩ := B_complete h hn
  exact ⟨q, hq, B_sound (by omega) hq⟩

end ExactPrimes
