module

public import ExactPrimes.Algorithm
public import ExactPrimes.Thresholds

/-!
# Disuguaglianze aritmetiche su `D`, `L` e sul seme (passo 1 della dimostrazione del Teorema 1)

Tutte senza usare `H_seed`. Servono sia alla correttezza (`Soundness.lean`) sia alla terminazione
(`Completeness.lean`).
-/

@[expose] public section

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

/-- Invariante della salita: se `p < L` e `k ≤ (bit p)²`, il primo successivo `N = 2kp + 1`
soddisfa ancora `N (n² + 1) < 2^(n-2)`. In particolare `N < 2^(n-2)`. -/
theorem next_inv {n p k : ℕ} (hn : 2 ≤ n) (hp0 : 0 < p) (hlt : p < L n)
    (hk : k ≤ Nat.size p ^ 2) : (2 * k * p + 1) * (n ^ 2 + 1) < 2 ^ (n - 2) := by
  have hpD := mul_D_lt_of_lt_L (n := n) (by omega) hlt
  have hD0 := D_pos (n := n) (by omega)
  have hplt : p < 2 ^ (n - 2) := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hD0) hpD
  have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
  have hsq1 : Nat.size p ^ 2 ≤ (n - 2) ^ 2 := Nat.pow_le_pow_left hsz 2
  have hsq2 : (n - 2) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have s0 : k + 1 ≤ n ^ 2 := by omega
  have s0' : (k + 1) * p ≤ n ^ 2 * p := Nat.mul_le_mul_right p s0
  have s1 : 2 * k * p + 1 ≤ 2 * n ^ 2 * p := by nlinarith
  have s2 := Nat.mul_le_mul_right (n ^ 2 + 1) s1
  have s3 : 2 * n ^ 2 * p * (n ^ 2 + 1) = p * D n := by
    unfold D
    ring
  rw [s3] at s2
  exact lt_of_le_of_lt s2 hpD

/-- Il seme soddisfa l'invariante della salita: `p₀ (n² + 1) < 2^(n-2)` per `n ≥ 127`. -/
theorem seed_inv {n : ℕ} (hn : 127 ≤ n) : seed * (n ^ 2 + 1) < 2 ^ (n - 2) := by
  have h1 := two_pow_56_mul_le hn
  have h2 : seed < 2 ^ 56 := by decide +kernel
  calc seed * (n ^ 2 + 1) < 2 ^ 56 * (n ^ 2 + 1) :=
        Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ 2 ^ (n - 2) := h1

/-- `log₂ D < n/4`, scritto tra interi come `D⁴ < 2^n` (passo 1 della dimostrazione). -/
theorem D_pow_four_lt {n : ℕ} (hn : 127 ≤ n) : D n ^ 4 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [D]
  | succ n hn ih =>
    have hnn : 127 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h1 : 32 * (n + 1) ^ 2 ≤ 33 * n ^ 2 := by nlinarith
    have h2 : 32 * ((n + 1) ^ 2 + 1) ≤ 33 * (n ^ 2 + 1) := by nlinarith
    have h3 : 1024 * D (n + 1) ≤ 1089 * D n := by
      have h12 := Nat.mul_le_mul h1 h2
      unfold D
      calc 1024 * (2 * (n + 1) ^ 2 * ((n + 1) ^ 2 + 1))
          = 2 * (32 * (n + 1) ^ 2 * (32 * ((n + 1) ^ 2 + 1))) := by ring
        _ ≤ 2 * (33 * n ^ 2 * (33 * (n ^ 2 + 1))) := Nat.mul_le_mul_left _ h12
        _ = 1089 * (2 * n ^ 2 * (n ^ 2 + 1)) := by ring
    have h4 : (1024 * D (n + 1)) ^ 4 ≤ (1089 * D n) ^ 4 := Nat.pow_le_pow_left h3 4
    have h5 : D (n + 1) ^ 4 * 1024 ^ 4 < 2 ^ (n + 1) * 1024 ^ 4 := by
      calc D (n + 1) ^ 4 * 1024 ^ 4 = (1024 * D (n + 1)) ^ 4 := by ring
        _ ≤ (1089 * D n) ^ 4 := h4
        _ = 1089 ^ 4 * D n ^ 4 := by ring
        _ < 1089 ^ 4 * 2 ^ n := (Nat.mul_lt_mul_left (by norm_num)).2 ih
        _ ≤ 2 * 1024 ^ 4 * 2 ^ n := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (n + 1) * 1024 ^ 4 := by ring
    exact Nat.lt_of_mul_lt_mul_right h5

/-- `L < 2^(n-2)` (parte di (4.1)). -/
theorem L_lt {n : ℕ} (hn : 127 ≤ n) : L n < 2 ^ (n - 2) := by
  by_contra hge
  have hA : 2 ^ (n - 2) ≤ L n := by omega
  have hD := D_pos (n := n) (by omega)
  have h2 : D n * L n ≤ 2 ^ (n - 2) + D n - 1 := by
    unfold L
    exact Nat.mul_div_le _ _
  have h1 : D n * 2 ^ (n - 2) ≤ D n * L n := Nat.mul_le_mul_left _ hA
  have hA2 : 2 ≤ 2 ^ (n - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD2 : 2 ≤ D n := by
    have h4 := four_D_lt_L hn
    have hs : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold D
    nlinarith
  have a : 2 * 2 ^ (n - 2) ≤ D n * 2 ^ (n - 2) := Nat.mul_le_mul_right _ hD2
  have b : D n * 2 ≤ D n * 2 ^ (n - 2) := Nat.mul_le_mul_left _ hA2
  omega

/-- `p₀ < L` (parte di (4.1)): la fase 1 esegue almeno un gradino. -/
theorem seed_lt_L {n : ℕ} (hn : 127 ≤ n) : seed < L n := by
  have h4 := D_pow_four_lt hn
  have hLD := le_D_mul_L (n := n) (by omega)
  have hpown : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hn2 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn2]
    rw [pow_add]
    ring
  have hD := D_pos (n := n) (by omega)
  have h3 : D n ^ 3 < 4 * L n := by
    have hmul : D n * D n ^ 3 < D n * (4 * L n) := by
      calc D n * D n ^ 3 = D n ^ 4 := by ring
        _ < 2 ^ n := h4
        _ = 4 * 2 ^ (n - 2) := hpown
        _ ≤ 4 * (D n * L n) := Nat.mul_le_mul_left _ hLD
        _ = D n * (4 * L n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hDge : 520321540 ≤ D n := by
    have h1 : 127 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    unfold D
    calc 520321540 = 2 * 127 ^ 2 * (127 ^ 2 + 1) := by norm_num
      _ ≤ 2 * n ^ 2 * (n ^ 2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have hcube : 520321540 ^ 3 ≤ D n ^ 3 := Nat.pow_le_pow_left hDge 3
  have hs : 4 * seed < 520321540 ^ 3 := by decide +kernel
  have := lt_of_lt_of_le hs hcube
  omega

/-- Forma intera di `L > 2^(3n/4 - 2)` nell'equazione (4.1): elevando alla quarta,
`2^(3n - 8) < L⁴`. -/
theorem two_pow_lt_L_pow_four {n : ℕ} (hn : 127 ≤ n) : 2 ^ (3 * n - 8) < L n ^ 4 := by
  have h4 := D_pow_four_lt hn
  have hLD := le_D_mul_L (n := n) (by omega)
  have hsplit : (2 ^ (n - 2)) ^ 4 = 2 ^ (3 * n - 8) * 2 ^ n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have h1 : (2 ^ (n - 2)) ^ 4 ≤ (D n * L n) ^ 4 := Nat.pow_le_pow_left hLD 4
  have h2 : 2 ^ (3 * n - 8) * D n ^ 4 < L n ^ 4 * D n ^ 4 := by
    calc 2 ^ (3 * n - 8) * D n ^ 4 < 2 ^ (3 * n - 8) * 2 ^ n :=
          (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).2 h4
      _ = (2 ^ (n - 2)) ^ 4 := hsplit.symm
      _ ≤ (D n * L n) ^ 4 := h1
      _ = L n ^ 4 * D n ^ 4 := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

/-- Forma intera di `2^(3n/4 - 2) > p₀` nell'equazione (4.1): `p₀⁴ < 2^(3n - 8)`. -/
theorem seed_pow_four_lt {n : ℕ} (hn : 127 ≤ n) : seed ^ 4 < 2 ^ (3 * n - 8) := by
  have h1 : seed ^ 4 < 2 ^ 192 := by decide +kernel
  have h2 : 2 ^ 192 ≤ 2 ^ (3 * n - 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le h1 h2

end ExactPrimes
