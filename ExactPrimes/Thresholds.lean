import Mathlib
import ExactPrimes.SmoothCount

/-!
# Corollario 1 del paper: soglie esplicite

**Stato:** `two_mul_sq_lt_two_pow` dimostrato; le due soglie sui numeri lisci sono enunciate e
da dimostrare a partire da `simplex_bound` (tappa M3 del piano).
-/

namespace ExactPrimes

/-- `2 m² < 2^(m-1)` per `m ≥ 9` (seconda parte del Corollario 1(1)). -/
theorem two_mul_sq_lt_two_pow {m : ℕ} (hm : 9 ≤ m) : 2 * m ^ 2 < 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1]
    nlinarith

/-- **Corollario 1(1).** Con le tre basi `{2, 3, 5}`: `Ψ(2^m - 1, 5) > 2 m²` per `m ≥ 45`. -/
theorem threshold_B3 {m : ℕ} (hm : 45 ≤ m) : 2 * m ^ 2 < Psi (2 ^ m - 1) 5 := by
  sorry

/-- **Corollario 1(2).** Con le nove basi `≤ 23`: `Ψ(2^(n-1) - 1, 23) > 8 n² (n² + 1)` per
`n ≥ 127`. -/
theorem threshold_B9 {n : ℕ} (hn : 127 ≤ n) :
    8 * n ^ 2 * (n ^ 2 + 1) < Psi (2 ^ (n - 1) - 1) 23 := by
  sorry

end ExactPrimes
