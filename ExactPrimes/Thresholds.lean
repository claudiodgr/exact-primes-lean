/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.SmoothCount
public import Mathlib.Tactic.NormNum.Prime

/-!
# Corollary 1: explicit thresholds

* `threshold_B3`: `Ψ(2^m - 1, 5) > 2 m²` for every `m ≥ 45`;
* `threshold_B9`: `Ψ(2^(n-1) - 1, 23) > 8 n² (n² + 1)` for every `n ≥ 127`;
* `two_mul_sq_lt_two_pow`: `2 m² < 2^(m-1)` for `m ≥ 9`.

Outline of the proof of the two thresholds: apply `simplex_bound_finset` at `X = 2^k`; lose one
unit when passing from `Ψ(2^k, b)` to `Ψ(2^k - 1, b)` (`Psi_succ_le`); bound the logarithms of
the primes by `ln r ≤ (b/a) ln 2`, obtained from the integer inequality `r^a ≤ 2^b`
(`log_le_mul_log_two`); what remains is a comparison of polynomials.

The bounds used are `3^41 ≤ 2^65`, `5^31 ≤ 2^72`, `7^26 ≤ 2^73`, `11^37 ≤ 2^128`,
`13^47 ≤ 2^174`, `17^34 ≤ 2^139`, `19^4 ≤ 2^17`, `23^21 ≤ 2^95`: tight enough to give exactly
the thresholds `45` and `127` of the paper.
-/

@[expose] public section

namespace ExactPrimes

open Finset

/-- `2 m² < 2^(m-1)` for `m ≥ 9` (second part of Corollary 1(1)). -/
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

/-- From the integer inequality `r^a ≤ 2^b` it follows that `ln r ≤ (b/a) ln 2`. -/
theorem log_le_mul_log_two (r a b : ℕ) (ha : 0 < a) (hr : 0 < r) (h : r ^ a ≤ 2 ^ b) :
    Real.log (r : ℝ) ≤ (b : ℝ) / (a : ℝ) * Real.log 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h' : (r : ℝ) ^ a ≤ (2 : ℝ) ^ b := by exact_mod_cast h
  have hlog := Real.log_le_log (pow_pos hr' a) h'
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ ha']
  linarith

/-- The simplex lower bound at `X = 2^k`, already restated for `Ψ(2^k - 1, b)`. -/
theorem simplex_two_pow (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime) {b : ℕ} (hb : ∀ r ∈ s, r ≤ b)
    (k : ℕ) :
    ((k : ℝ) * Real.log 2) ^ #s / ((#s).factorial * ∏ r ∈ s, Real.log (r : ℝ)) ≤
      (Psi (2 ^ k - 1) b : ℝ) + 1 := by
  have h := simplex_bound_finset s hs ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num))
  have e : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by norm_num
  have hfloor : ⌊(2 : ℝ) ^ k⌋₊ = 2 ^ k := by
    rw [e]
    exact Nat.floor_natCast _
  rw [hfloor, Real.log_pow] at h
  have h1 : cnt s (2 ^ k) ≤ Psi (2 ^ k) b := cnt_le_Psi hb _
  have h2 : Psi (2 ^ k) b ≤ Psi (2 ^ k - 1) b + 1 := by
    have h := Psi_succ_le (2 ^ k - 1) b
    have hpos : 0 < 2 ^ k := by positivity
    rwa [Nat.sub_add_cancel hpos] at h
  have h3 : (cnt s (2 ^ k) : ℝ) ≤ (Psi (2 ^ k - 1) b : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  exact h.trans h3

/-- **Corollary 1(1).** With the three bases `{2, 3, 5}`: `Ψ(2^m - 1, 5) > 2 m²` for
`m ≥ 45`. -/
theorem threshold_B3 {m : ℕ} (hm : 45 ≤ m) : 2 * m ^ 2 < Psi (2 ^ m - 1) 5 := by
  have hs : ∀ r ∈ ({2, 3, 5} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hb : ∀ r ∈ ({2, 3, 5} : Finset ℕ), r ≤ 5 := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    omega
  have h := simplex_two_pow {2, 3, 5} hs hb m
  have hcard : #({2, 3, 5} : Finset ℕ) = 3 := by decide
  have hprod : ∏ r ∈ ({2, 3, 5} : Finset ℕ), Real.log (r : ℝ) =
      Real.log 2 * (Real.log 3 * Real.log 5) := by
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    norm_num
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hcard, hprod, hfact] at h
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5p : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h3 : Real.log 3 ≤ 65 / 41 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 3 41 65 (by norm_num) (by norm_num) (by norm_num)
  have h5 : Real.log 5 ≤ 72 / 31 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 5 31 72 (by norm_num) (by norm_num) (by norm_num)
  have hden : 6 * (Real.log 2 * (Real.log 3 * Real.log 5)) ≤
      6 * (Real.log 2 * (65 / 41 * Real.log 2 * (72 / 31 * Real.log 2))) := by
    gcongr
  have hdpos : 0 < 6 * (Real.log 2 * (Real.log 3 * Real.log 5)) := by positivity
  have hx : (45 : ℝ) ≤ m := by exact_mod_cast hm
  have hnum : 0 ≤ ((m : ℝ) * Real.log 2) ^ 3 := by positivity
  have h1 := div_le_div_of_nonneg_left hnum hdpos hden
  have h2 : ((m : ℝ) * Real.log 2) ^ 3 /
      (6 * (Real.log 2 * (65 / 41 * Real.log 2 * (72 / 31 * Real.log 2)))) =
      (m : ℝ) ^ 3 * (1271 / 28080) := by
    field_simp
    ring
  have h4 : 2 * (m : ℝ) ^ 2 + 1 < (m : ℝ) ^ 3 * (1271 / 28080) := by
    nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.2 hx),
      mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)]
  have h6 : 2 * (m : ℝ) ^ 2 < (Psi (2 ^ m - 1) 5 : ℝ) := by
    rw [← h2] at h4
    linarith
  exact_mod_cast h6

/-- **Corollary 1(2).** With the nine bases `≤ 23`: `Ψ(2^(n-1) - 1, 23) > 8 n² (n² + 1)` for
`n ≥ 127`. -/
theorem threshold_B9 {n : ℕ} (hn : 127 ≤ n) :
    8 * n ^ 2 * (n ^ 2 + 1) < Psi (2 ^ (n - 1) - 1) 23 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 126 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  have hs : ∀ r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hb : ∀ r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), r ≤ 23 := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    omega
  have h := simplex_two_pow {2, 3, 5, 7, 11, 13, 17, 19, 23} hs hb k
  have hcard : #({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) = 9 := by decide
  have hprod : ∏ r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), Real.log (r : ℝ) =
      Real.log 2 * (Real.log 3 * (Real.log 5 * (Real.log 7 * (Real.log 11 * (Real.log 13 *
        (Real.log 17 * (Real.log 19 * Real.log 23))))))) := by
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_insert (by decide), prod_singleton]
    norm_num
  have hfact : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hcard, hprod, hfact] at h
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have p5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have p7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have p11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have p13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have p17 : 0 < Real.log 17 := Real.log_pos (by norm_num)
  have p19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have p23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have u3 : Real.log 3 ≤ 65 / 41 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 3 41 65 (by norm_num) (by norm_num) (by norm_num)
  have u5 : Real.log 5 ≤ 72 / 31 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 5 31 72 (by norm_num) (by norm_num) (by norm_num)
  have u7 : Real.log 7 ≤ 73 / 26 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 7 26 73 (by norm_num) (by norm_num) (by norm_num)
  have u11 : Real.log 11 ≤ 128 / 37 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 11 37 128 (by norm_num) (by norm_num) (by norm_num)
  have u13 : Real.log 13 ≤ 174 / 47 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 13 47 174 (by norm_num) (by norm_num) (by norm_num)
  have u17 : Real.log 17 ≤ 139 / 34 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 17 34 139 (by norm_num) (by norm_num) (by norm_num)
  have u19 : Real.log 19 ≤ 17 / 4 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 19 4 17 (by norm_num) (by norm_num) (by norm_num)
  have u23 : Real.log 23 ≤ 95 / 21 * Real.log 2 := by
    exact_mod_cast log_le_mul_log_two 23 21 95 (by norm_num) (by norm_num) (by norm_num)
  have hden : 362880 * (Real.log 2 * (Real.log 3 * (Real.log 5 * (Real.log 7 * (Real.log 11 *
      (Real.log 13 * (Real.log 17 * (Real.log 19 * Real.log 23)))))))) ≤
      362880 * (Real.log 2 * (65 / 41 * Real.log 2 * (72 / 31 * Real.log 2 *
        (73 / 26 * Real.log 2 * (128 / 37 * Real.log 2 * (174 / 47 * Real.log 2 *
          (139 / 34 * Real.log 2 * (17 / 4 * Real.log 2 * (95 / 21 * Real.log 2))))))))) := by
    gcongr
  have hdpos : 0 < 362880 * (Real.log 2 * (Real.log 3 * (Real.log 5 * (Real.log 7 *
      (Real.log 11 * (Real.log 13 * (Real.log 17 * (Real.log 19 * Real.log 23)))))))) := by
    positivity
  have hy : (126 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum : 0 ≤ ((k : ℝ) * Real.log 2) ^ 9 := by positivity
  have h1 := div_le_div_of_nonneg_left hnum hdpos hden
  have h2 : ((k : ℝ) * Real.log 2) ^ 9 /
      (362880 * (Real.log 2 * (65 / 41 * Real.log 2 * (72 / 31 * Real.log 2 *
        (73 / 26 * Real.log 2 * (128 / 37 * Real.log 2 * (174 / 47 * Real.log 2 *
          (139 / 34 * Real.log 2 * (17 / 4 * Real.log 2 * (95 / 21 * Real.log 2)))))))))) =
      (k : ℝ) ^ 9 * (2210269 / 8347313793024000) := by
    field_simp
    ring
  -- polynomial comparison: `8 n⁴ + 8 n² + 1 < y⁹ · c` with `n = y + 1`, `y ≥ 126`
  have hy0 : (0 : ℝ) ≤ k := by linarith
  have hy2 : (126 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
  have hy4 : (126 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
  have hy5 : (126 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hy 5
  have hy9 : (126 : ℝ) ^ 5 * (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 9 := by
    have e : (k : ℝ) ^ 9 = (k : ℝ) ^ 5 * (k : ℝ) ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hy5 (by positivity)
  have hC : (126 : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
    have e : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hy2 (by positivity)
  have hA : (126 * ((k : ℝ) + 1)) ^ 4 ≤ (127 * (k : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hB : (126 * ((k : ℝ) + 1)) ^ 2 ≤ (127 * (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hF : (8 * ((k : ℝ) + 1) ^ 4 + 8 * ((k : ℝ) + 1) ^ 2 + 1) * 126 ^ 4 ≤
      2081286161 * (k : ℝ) ^ 4 := by
    linarith [hA, hB, hC, hy4]
  have hpos9 : (0 : ℝ) < (k : ℝ) ^ 9 := by positivity
  have h4 : 8 * ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 2 + 1) + 1 <
      (k : ℝ) ^ 9 * (2210269 / 8347313793024000) := by
    linarith [hF, hy9, hpos9]
  have h6 : 8 * ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 2 + 1) < (Psi (2 ^ k - 1) 23 : ℝ) := by
    rw [← h2] at h4
    linarith
  exact_mod_cast h6

end ExactPrimes
