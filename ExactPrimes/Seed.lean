/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Pocklington
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.NormNum.Prime

/-!
# Chain certificates and the seed prime `p₀`

A chain *link* leads from a prime `p` to the prime `N = 2kp + 1` by means of a base `a`.
`cert22` is test (2.2) of the paper; `linkCheck` adds the conditions `k ≥ 1` and `2k < p`. Both
are evaluated by the Lean kernel, without `native_decide`. `prime_of_linkCheck` proves that a
successful check implies primality.

The seed chain is the one of Section 3.1 of the paper (OEIS A059411):
`5 → 11 → 23 → 47 → 283 → … → 227290878674737`, certified throughout with base 2.
-/

@[expose] public section

namespace ExactPrimes

open Mathlib.Tactic.Primality (powMod powMod_def)

/-- Test (2.2) of the paper for the candidate `N = 2kp + 1` and the base `a`:
`a^(N-1) ≡ 1 (mod N)` and `gcd(a^(2k) - 1, N) = 1`. This is what the algorithm calls
"certifying" a candidate. -/
def cert22 (p k a : ℕ) : Bool :=
  (powMod a (2 * k * p) (2 * k * p + 1) == 1) &&
    (Nat.gcd (powMod a (2 * k) (2 * k * p + 1) - 1) (2 * k * p + 1) == 1)

/-- Full check of a link `p ↦ 2kp + 1` with base `a`: `k ≥ 1`, `2k < p` and test (2.2).
This is what the certificate verifier does. -/
def linkCheck (p k a : ℕ) : Bool :=
  decide (0 < k) && decide (2 * k < p) && cert22 p k a

/-- `linkCheck` unfolds to its three conditions: `k ≥ 1`, `2k < p` and test (2.2). -/
theorem linkCheck_iff {p k a : ℕ} :
    linkCheck p k a = true ↔ 0 < k ∧ 2 * k < p ∧ cert22 p k a = true := by
  simp [linkCheck, and_assoc]

/-- A successful link check from a prime `p` proves that `2kp + 1` is prime (Lemma 2,
soundness). -/
theorem prime_of_linkCheck {p k a : ℕ} (hp : p.Prime) (h : linkCheck p k a = true) :
    (2 * k * p + 1).Prime := by
  simp only [linkCheck, cert22, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, powMod_def] at h
  obtain ⟨⟨hk, hkp⟩, h1, h2⟩ := h
  have hp0 := hp.pos
  have hpos : 0 < 2 * k * p := by positivity
  set N := 2 * k * p + 1 with hN
  have hN1 : 1 < N := by omega
  refine prime_of_pocklington (a := a) hp hk hkp ?_ ?_
  · unfold Nat.ModEq
    rw [h1, Nat.mod_eq_of_lt hN1]
  · have hr : 1 ≤ a ^ (2 * k) % N := by
      by_contra hlt
      have h0 : a ^ (2 * k) % N = 0 := by omega
      rw [h0, Nat.zero_sub, Nat.gcd_zero_left] at h2
      omega
    have hsplit : a ^ (2 * k) - 1 = N * (a ^ (2 * k) / N) + (a ^ (2 * k) % N - 1) := by
      have := Nat.div_add_mod (a ^ (2 * k)) N
      omega
    have hmod : (a ^ (2 * k) - 1) % N = (a ^ (2 * k) % N - 1) % N := by
      rw [hsplit, Nat.mul_add_mod]
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h2

/-- Endpoint of a chain of links `(k, a)` starting from `p`. -/
def chainEnd : ℕ → List (ℕ × ℕ) → ℕ
  | p, [] => p
  | p, (k, _) :: l => chainEnd (2 * k * p + 1) l

/-- Check of a whole chain. -/
def chainCheck : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | p, (k, a) :: l => linkCheck p k a && chainCheck (2 * k * p + 1) l

/-- A successful chain check from a prime `p` proves that the endpoint of the chain is prime. -/
theorem prime_chainEnd {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (h : chainCheck p l = true) : (chainEnd p l).Prime := by
  induction l generalizing p with
  | nil => simpa [chainEnd] using hp
  | cons x l ih =>
    obtain ⟨k, a⟩ := x
    simp only [chainCheck, Bool.and_eq_true] at h
    exact ih (prime_of_linkCheck hp h.1) h.2

/-- The seed prime `p₀` of the paper (48 bits). -/
def seed : ℕ := 227290878674737

/-- The chain `5 → … → p₀`: multipliers `1,1,1,3,3,6,6,15,14,1,6,30,8,24`, base 2. -/
def seedChain : List (ℕ × ℕ) :=
  [(1, 2), (1, 2), (1, 2), (3, 2), (3, 2), (6, 2), (6, 2), (15, 2), (14, 2), (1, 2), (6, 2),
    (30, 2), (8, 2), (24, 2)]

/-- The seed chain ends at `p₀`. -/
theorem seedChain_end : chainEnd 5 seedChain = seed := by decide +kernel

/-- Every link of the seed chain passes `linkCheck` (kernel evaluation). -/
theorem seedChain_check : chainCheck 5 seedChain = true := by decide +kernel

/-- **Section 3.1.** The seed is prime, by the chain certificate of the paper. -/
theorem seed_prime : seed.Prime := by
  have h := prime_chainEnd (by norm_num : Nat.Prime 5) seedChain_check
  rwa [seedChain_end] at h

/-- The seed has exactly 48 bits. -/
theorem seed_size : Nat.size seed = 48 := by
  have h1 : seed < 2 ^ 48 := by decide +kernel
  have h2 : 2 ^ 47 ≤ seed := by decide +kernel
  exact le_antisymm (Nat.size_le.2 h1) (Nat.lt_size.2 h2)

end ExactPrimes
