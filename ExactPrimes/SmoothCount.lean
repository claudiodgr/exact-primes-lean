import Mathlib

/-!
# Lemma 1 del paper: minorazione "del simplesso" per i numeri lisci

`Psi Y b` è `Ψ(Y, b)`: quanti interi in `[1, Y]` hanno tutti i fattori primi `≤ b`.

**Stato: enunciato fissato, dimostrazione da fare** (tappa M2 del piano).
L'enunciato è nella forma "chiusa" `Ψ(⌊X⌋, b) ≥ (ln X)^t / (t! ∏ ln rᵢ)`, che basta per il
Corollario 1 (vedi `Thresholds.lean`); la forma del paper con `⌈X⌉ - 1` è un raffinamento.
-/

namespace ExactPrimes

/-- `Ψ(Y, b)`: numero di interi `b`-lisci in `[1, Y]`. -/
abbrev Psi (Y b : ℕ) : ℕ := (Nat.smoothNumbersUpTo Y (b + 1)).card

/-- **Lemma 1** (Konyagin–Pomerance, Lemma 2.2). Se `r₁ < … < r_t` sono i primi `≤ b` e
`X ≥ 1` è reale, allora `Ψ(⌊X⌋, b) ≥ (ln X)^t / (t! · ∏ ln rᵢ)`. -/
theorem simplex_bound (b : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi ⌊X⌋₊ b : ℝ) := by
  sorry

end ExactPrimes
