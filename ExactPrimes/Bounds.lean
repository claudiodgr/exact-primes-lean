import Mathlib
import ExactPrimes.Algorithm
import ExactPrimes.Thresholds

/-!
# Disuguaglianze aritmetiche su `D`, `L` e sul seme (passo 1 della dimostrazione del Teorema 1)

Tutte senza ipotesi. Servono sia alla correttezza (`Soundness.lean`) sia alla terminazione
(`Completeness.lean`).
-/

namespace ExactPrimes

/-- Per un primo raggiunto dalla salita (`p ≥ p₀`, quindi almeno 48 bit) ogni moltiplicatore
`k ≤ (bit p)²` soddisfa `2k < p`: l'algoritmo non ha bisogno di controllarlo. -/
theorem two_mul_lt_of_le_sq {p k : ℕ} (hseed : seed ≤ p) (hk : k ≤ Nat.size p ^ 2) :
    2 * k < p := by
  have hm48 : 48 ≤ Nat.size p := by
    rw [← seed_size]
    exact Nat.size_le_size hseed
  have hpge : 2 ^ (Nat.size p - 1) ≤ p := Nat.lt_size.1 (by omega)
  have t := two_mul_sq_lt_two_pow (m := Nat.size p) (by omega)
  omega

theorem D_pos {n : ℕ} (hn : 1 ≤ n) : 0 < D n := by
  have : 0 < n := hn
  unfold D
  positivity

/-- `L = ⌈2^(n-2) / D⌉` soddisfa `2^(n-2) ≤ D · L`. -/
theorem le_D_mul_L {n : ℕ} (hn : 1 ≤ n) : 2 ^ (n - 2) ≤ D n * L n := by
  have hD := D_pos hn
  unfold L
  have hdm := Nat.div_add_mod (2 ^ (n - 2) + D n - 1) (D n)
  have hlt := Nat.mod_lt (2 ^ (n - 2) + D n - 1) hD
  omega

/-- Se `p < L` allora `p · D < 2^(n-2)`. -/
theorem mul_D_lt_of_lt_L {n p : ℕ} (hn : 1 ≤ n) (h : p < L n) : p * D n < 2 ^ (n - 2) := by
  have hD := D_pos hn
  have h1 : D n * (p + 1) ≤ D n * L n := Nat.mul_le_mul_left _ h
  have h2 : D n * L n ≤ 2 ^ (n - 2) + D n - 1 := by
    unfold L
    exact Nat.mul_div_le _ _
  have hA : 0 < 2 ^ (n - 2) := by positivity
  have e : D n * (p + 1) = p * D n + D n := by ring
  omega

/-- `D² · 2^44 ≤ 2^n` per `n ≥ 127`: in particolare `D` è molto più piccolo di `2^(n/2)`. -/
theorem D_sq_mul_le {n : ℕ} (hn : 127 ≤ n) : D n ^ 2 * 2 ^ 44 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [D]
  | succ n hn ih =>
    have hnn : 127 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h1 : 8 * (n + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
    have h2 : 8 * ((n + 1) ^ 2 + 1) ≤ 9 * (n ^ 2 + 1) := by nlinarith
    have h3 : 64 * D (n + 1) ≤ 81 * D n := by
      have h12 := Nat.mul_le_mul h1 h2
      unfold D
      calc 64 * (2 * (n + 1) ^ 2 * ((n + 1) ^ 2 + 1))
          = 2 * (8 * (n + 1) ^ 2 * (8 * ((n + 1) ^ 2 + 1))) := by ring
        _ ≤ 2 * (9 * n ^ 2 * (9 * (n ^ 2 + 1))) := Nat.mul_le_mul_left _ h12
        _ = 81 * (2 * n ^ 2 * (n ^ 2 + 1)) := by ring
    have h4 : (64 * D (n + 1)) ^ 2 ≤ (81 * D n) ^ 2 := Nat.pow_le_pow_left h3 2
    have h5 : D (n + 1) ^ 2 * 2 ^ 44 * 4096 ≤ 2 ^ (n + 1) * 4096 := by
      calc D (n + 1) ^ 2 * 2 ^ 44 * 4096 = (64 * D (n + 1)) ^ 2 * 2 ^ 44 := by ring
        _ ≤ (81 * D n) ^ 2 * 2 ^ 44 := Nat.mul_le_mul_right _ h4
        _ = 6561 * (D n ^ 2 * 2 ^ 44) := by ring
        _ ≤ 6561 * 2 ^ n := Nat.mul_le_mul_left _ ih
        _ ≤ 8192 * 2 ^ n := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (n + 1) * 4096 := by ring
    exact Nat.le_of_mul_le_mul_right h5 (by norm_num)

/-- `4D < L` per `n ≥ 127` (parte di (4.1) nel paper). -/
theorem four_D_lt_L {n : ℕ} (hn : 127 ≤ n) : 4 * D n < L n := by
  by_contra hle
  have hle' : L n ≤ 4 * D n := by omega
  have h1 : D n * L n ≤ D n * (4 * D n) := Nat.mul_le_mul_left _ hle'
  have h2 := le_D_mul_L (n := n) (by omega)
  have h3 := D_sq_mul_le hn
  have e : D n * (4 * D n) = 4 * D n ^ 2 := by ring
  have hpown : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hn2 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn2]
    rw [pow_add]
    ring
  have hD2 : 0 < D n ^ 2 := by
    have := D_pos (n := n) (by omega)
    positivity
  omega

/-- `2^56 (n² + 1) ≤ 2^(n-2)` per `n ≥ 127`: serve a far partire la salita dal seme. -/
theorem two_pow_56_mul_le {n : ℕ} (hn : 127 ≤ n) : 2 ^ 56 * (n ^ 2 + 1) ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : (n + 1) ^ 2 + 1 ≤ 2 * (n ^ 2 + 1) := by nlinarith
    rw [e]
    calc 2 ^ 56 * ((n + 1) ^ 2 + 1) ≤ 2 ^ 56 * (2 * (n ^ 2 + 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 56 * (n ^ 2 + 1)) := by ring
      _ ≤ 2 * 2 ^ (n - 2) := Nat.mul_le_mul_left _ ih

end ExactPrimes
