/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Seed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.Prime

/-!
# Hypothesis `H_seed` (Section 3.2) and the counterexample to its unrestricted form (Remark 3)

`W p = 2p (log₂ p)²`, `U p = p (log₂ p)⁵`.
`WindowProp p`: for every real `X ∈ [2p, U p]`, the interval `(X, X + W p]` contains a prime
`q ≡ 1 (mod 2p)`.

* `HSeed`: `WindowProp p` for every prime `p ≥ p₀`. This is the hypothesis of the paper; it is
  **not proved**.
* `HAP`: the unrestricted form, for every prime `p ≥ 3`.
* `not_HAP`: the unrestricted form is false (`p = 5`, `X = 331`), as found in the independent
  verification by C. Di Grazia: the candidates `341, 351, 361, 371, 381` are all composite.
-/

@[expose] public section

namespace ExactPrimes

/-- Window width: `W(p) = 2p (log₂ p)²`. -/
noncomputable def W (p : ℕ) : ℝ := 2 * p * Real.logb 2 p ^ 2

/-- Upper end of the domain: `U(p) = p (log₂ p)⁵`. -/
noncomputable def U (p : ℕ) : ℝ := p * Real.logb 2 p ^ 5

/-- The window property for the modulus `2p`. -/
def WindowProp (p : ℕ) : Prop :=
  ∀ X : ℝ, 2 * (p : ℝ) ≤ X → X ≤ U p →
    ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD 2 * p] ∧ X < q ∧ (q : ℝ) ≤ X + W p

/-- **Hypothesis `H_seed`** (Hypothesis 1 of the paper). -/
def HSeed : Prop := ∀ p : ℕ, p.Prime → seed ≤ p → WindowProp p

/-- The unrestricted form of the hypothesis, for all primes `p ≥ 3`. -/
def HAP : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → WindowProp p

/-- `2.3219 < log₂ 5 < 2.322`. -/
theorem logb_two_five_bounds : 2.3219 < Real.logb 2 5 ∧ Real.logb 2 5 < 2.322 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have h2pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [← Real.log_div_log]
  constructor
  · rw [lt_div_iff₀ h2pos]
    nlinarith
  · rw [div_lt_iff₀ h2pos]
    nlinarith

/-- **Remark 3.** The window property fails for `p = 5` (at `X = 331`). -/
theorem not_windowProp_five : ¬ WindowProp 5 := by
  intro h
  obtain ⟨hl, hu⟩ := logb_two_five_bounds
  have hl0 : (0 : ℝ) < Real.logb 2 5 := by linarith
  -- `331 ≤ U 5`
  have hU : (331 : ℝ) ≤ U 5 := by
    have h5 : (2.3219 : ℝ) ^ 5 ≤ Real.logb 2 5 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hl.le 5
    have : (331 : ℝ) ≤ 5 * (2.3219 : ℝ) ^ 5 := by norm_num
    simp only [U]
    push_cast
    linarith
  -- `W 5 < 54`
  have hW : W 5 < 54 := by
    have h2 : Real.logb 2 5 ^ 2 < (2.322 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hu hl0.le (by norm_num)
    have : 2 * 5 * (2.322 : ℝ) ^ 2 < 54 := by norm_num
    simp only [W]
    push_cast
    linarith
  obtain ⟨q, hq, hmod, hlo, hhi⟩ := h 331 (by norm_num) hU
  have hq1 : 331 < q := by exact_mod_cast hlo
  have hq2 : q ≤ 384 := by
    have : (q : ℝ) < 385 := by linarith
    have : q < 385 := by exact_mod_cast this
    omega
  have hq3 : q % 10 = 1 := by
    have := hmod
    unfold Nat.ModEq at this
    simpa using this
  -- only 341, 351, 361, 371, 381 remain
  have : q = 341 ∨ q = 351 ∨ q = 361 ∨ q = 371 ∨ q = 381 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hq

/-- **Remark 3.** The unrestricted form of the hypothesis (all primes `p ≥ 3`) is false. -/
theorem not_HAP : ¬ HAP := fun h =>
  not_windowProp_five (h 5 (by norm_num) (by norm_num))

end ExactPrimes
