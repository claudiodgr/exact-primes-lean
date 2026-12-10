/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Algorithm
public import ExactPrimes.SmallTableData

/-!
# Step 1 of the algorithm: the table for `2 ≤ n ≤ 126`, and the full algorithm `B(n)`

* `q n` is the entry `q_n` of the 125-entry table.
* `q_spec`: every entry is a prime of exactly `n` bits (unconditionally). For `n ≤ 24` by trial
  division; for `25 ≤ n ≤ 126` by a Pocklington link from the entry of `⌊n/2⌋ + 2` bits.
* `q_rule`: the table is the one produced by the reference rule of the paper (the smallest
  `n`-bit prime for `n ≤ 24`; the smallest `k` certified with the primes `≤ 37` otherwise).
* `B`: the full algorithm, Steps 1–4.

All checks are evaluated by the Lean kernel (`decide +kernel`), without `native_decide`.
-/

@[expose] public section

namespace ExactPrimes

/-- The entry `q_n` of the table (`2 ≤ n ≤ 126`). -/
def q (n : ℕ) : ℕ := smallTableData.getD (n - 2) 0

/-- Trial division for numbers below `2^24`: no `d ∈ [2, 4096]` with `d² ≤ n` divides `n`. -/
def isPrimeTD (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 4095).all (fun d => decide (n < d * d) || (n % d != 0))

/-- Trial division is sound: a number below `2^24` accepted by `isPrimeTD` is prime. -/
theorem prime_of_isPrimeTD {n : ℕ} (hn : n < 2 ^ 24) (h : isPrimeTD n = true) : n.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hd := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [pow_two] at hsq
  have hn' : n < 4096 * 4096 := by
    have : (2 : ℕ) ^ 24 = 4096 * 4096 := by norm_num
    omega
  have hlt : n.minFac < 4096 := by
    by_contra hge
    have h4 : 4096 ≤ n.minFac := by omega
    have := Nat.mul_le_mul h4 h4
    omega
  have hmem : n.minFac ∈ List.range' 2 4095 := by
    rw [List.mem_range'_1]
    exact ⟨hd.two_le, by omega⟩
  rcases hall _ hmem with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Check of the entry `n`: bit length and primality (trial division, or a Pocklington link
from the entry of `⌊n/2⌋ + 2` bits). -/
def smallOK (n : ℕ) : Bool :=
  decide (2 ^ (n - 1) ≤ q n) && decide (q n < 2 ^ n) &&
    (if n ≤ 24 then isPrimeTD (q n)
     else
       decide (q n = 2 * (smallLinkData.getD (n - 25) (0, 0)).1 * q (n / 2 + 2) + 1) &&
         linkCheck (q (n / 2 + 2)) (smallLinkData.getD (n - 25) (0, 0)).1
           (smallLinkData.getD (n - 25) (0, 0)).2)

set_option maxRecDepth 100000 in
/-- All 125 entries of the table pass the check `smallOK` (kernel evaluation). -/
theorem smallOK_all : (List.range' 2 125).all smallOK = true := by decide +kernel

/-- **Table, correctness.** For `2 ≤ n ≤ 126` the entry `q n` is a prime of exactly `n`
bits. -/
theorem q_spec : ∀ n, 2 ≤ n → n ≤ 126 → (q n).Prime ∧ 2 ^ (n - 1) ≤ q n ∧ q n < 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h2 h126
    have hok : smallOK n = true :=
      List.all_eq_true.1 smallOK_all n (by rw [List.mem_range'_1]; omega)
    simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlo, hhi⟩, hrest⟩ := hok
    refine ⟨?_, hlo, hhi⟩
    by_cases h24 : n ≤ 24
    · simp only [h24, ↓reduceIte] at hrest
      exact prime_of_isPrimeTD
        (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) h24)) hrest
    · simp only [h24, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨heq, hlink⟩ := hrest
      have hp := (ih (n / 2 + 2) (by omega) (by omega) (by omega)).1
      rw [heq]
      exact prime_of_linkCheck hp hlink

/-- The twelve primes `≤ 37` used by the reference rule of the table. -/
def B12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- The reference rule of the paper for the entry `n`: for `n ≤ 24`, no prime lies between
`2^(n-1)` and `q n`; for `n ≥ 25`, the increasing scan of the `k` with
`2kp + 1 ∈ [2^(n-1), 2^n)`, `p = q (⌊n/2⌋ + 2)`, with the bases `≤ 37`, stops exactly at the
recorded pair. -/
def smallRuleOK (n : ℕ) : Bool :=
  if n ≤ 24 then (List.range' (2 ^ (n - 1)) (q n - 2 ^ (n - 1))).all (fun m => !isPrimeTD m)
  else
    scan B12 (q (n / 2 + 2)) ((2 ^ (n - 2) + q (n / 2 + 2) - 1) / q (n / 2 + 2))
        ((2 ^ (n - 1) - 1) / q (n / 2 + 2) + 1 -
          (2 ^ (n - 2) + q (n / 2 + 2) - 1) / q (n / 2 + 2)) ==
      some (smallLinkData.getD (n - 25) (0, 0))

set_option maxRecDepth 100000 in
/-- **Table, reference rule.** All 125 entries follow the rule of the paper. -/
theorem q_rule : (List.range' 2 125).all smallRuleOK = true := by decide +kernel

/-- **The full Algorithm `B(n)`** (Steps 1–4 of Section 3.3): table lookup for `n ≤ 126`,
climb and landing for `n ≥ 127`. -/
def B (n : ℕ) : Option ℕ := if n ≤ 126 then some (q n) else Blarge n

/-- Section 5: the 64-bit entry is the value `q(64)` reported in the paper. -/
theorem q_64 : q 64 = 9223372646902029691 := by decide +kernel

end ExactPrimes
