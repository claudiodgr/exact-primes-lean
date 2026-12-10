/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

/-!
# Lemma 2: the constant-base Pocklington criterion for `N = 2kp + 1`

* `ExactPrimes.dvd_pred_of_prime_dvd`: every prime divisor of `N` is `≡ 1 (mod p)`.
* `ExactPrimes.prime_of_pocklington_odd`: Remark 2(a), soundness up to `k ≤ 2p`.
* `ExactPrimes.prime_of_pocklington`: soundness. If `p` is prime, `2k < p`,
  `a ^ (N-1) ≡ 1 (mod N)` and `gcd (a ^ (2k) - 1, N) = 1`, then `N = 2kp + 1` is prime.
* `ExactPrimes.exists_witness`: constant-base completeness. If `N = 2kp + 1` is prime and there
  are more than `2k` `b`-smooth numbers up to `N - 1`, then some prime `a ≤ b` is a witness.

Reference: R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time
Without AKS or GRH*, Lemma 2 (DOI 10.5281/zenodo.24988586).
-/

@[expose] public section

namespace ExactPrimes

/-- Core of the Pocklington test: if `a` passes test (2.2) for `N = 2kp + 1`, then every prime
divisor `q` of `N` satisfies `q ≡ 1 (mod p)`. -/
theorem dvd_pred_of_prime_dvd {p k a q : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1)
    (hqprime : q.Prime) (hqN : q ∣ 2 * k * p + 1) : p ∣ q - 1 := by
  have hp0 : 0 < p := hp.pos
  have hN2 : 2 ≤ 2 * k * p + 1 := by
    have : 0 < 2 * k * p := by positivity
    omega
  have : Fact q.Prime := ⟨hqprime⟩
  have : Fact p.Prime := ⟨hp⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), Nat.zero_sub, Nat.gcd_zero_left] at h2
    omega
  -- in `ZMod q`: `(a ^ (2k)) ^ p = 1` but `a ^ (2k) ≠ 1`, so the order is exactly `p`
  have e1 : ((a : ZMod q) ^ (2 * k)) ^ p = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.of_dvd hqN h1)
    rw [← pow_mul]
    simpa using h
  have e2 : (a : ZMod q) ^ (2 * k) ≠ 1 := by
    intro h
    have hpos : 1 ≤ a ^ (2 * k) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ha)
    have hdvd : q ∣ a ^ (2 * k) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
      simp [h]
    have hgcd : q ∣ Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) := Nat.dvd_gcd hdvd hqN
    rw [h2] at hgcd
    exact hqprime.one_lt.ne' (Nat.dvd_one.1 hgcd)
  have hord : orderOf ((a : ZMod q) ^ (2 * k)) = p := orderOf_eq_prime e1 e2
  have hne : (a : ZMod q) ^ (2 * k) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at e1
    exact zero_ne_one e1
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hne

/-- **Lemma 2, soundness.** The Pocklington test for `N = 2kp + 1` with `2k < p`. -/
theorem prime_of_pocklington {p k a : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : 2 * k < p)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) :
    (2 * k * p + 1).Prime := by
  have hp0 : 0 < p := hp.pos
  have hN2 : 2 ≤ 2 * k * p + 1 := by
    have : 0 < 2 * k * p := by positivity
    omega
  by_contra hNp
  -- the least prime factor `q` of `N` satisfies `q ^ 2 ≤ N`
  have hqprime : (2 * k * p + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : (2 * k * p + 1).minFac ∣ 2 * k * p + 1 := Nat.minFac_dvd _
  have hqsq : (2 * k * p + 1).minFac ^ 2 ≤ 2 * k * p + 1 :=
    Nat.minFac_sq_le_self (by omega) hNp
  -- but `p ∣ q - 1`, that is `q ≥ p + 1`, hence `q ^ 2 > N`: a contradiction
  have hdiv := dvd_pred_of_prime_dvd hp hk h1 h2 hqprime hqN
  have hq1 := hqprime.one_lt
  have hpq : p + 1 ≤ (2 * k * p + 1).minFac := by
    have := Nat.le_of_dvd (by omega) hdiv
    omega
  have hsq : (p + 1) ^ 2 ≤ (2 * k * p + 1).minFac ^ 2 := Nat.pow_le_pow_left hpq 2
  nlinarith

/-- **Remark 2(a).** For odd `p`, soundness holds up to `k ≤ 2p`: every prime divisor `q` of
`N` is odd and `≡ 1 (mod p)`, hence `q ≡ 1 (mod 2p)` and `q ≥ 2p + 1 > √N`. -/
theorem prime_of_pocklington_odd {p k a : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 0 < k)
    (hkp : k ≤ 2 * p)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) :
    (2 * k * p + 1).Prime := by
  have hp0 : 0 < p := hp.pos
  have hN2 : 2 ≤ 2 * k * p + 1 := by
    have : 0 < 2 * k * p := by positivity
    omega
  by_contra hNp
  have hqprime : (2 * k * p + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : (2 * k * p + 1).minFac ∣ 2 * k * p + 1 := Nat.minFac_dvd _
  have hqsq : (2 * k * p + 1).minFac ^ 2 ≤ 2 * k * p + 1 :=
    Nat.minFac_sq_le_self (by omega) hNp
  have hdiv := dvd_pred_of_prime_dvd hp hk h1 h2 hqprime hqN
  have hq1 := hqprime.one_lt
  -- `q` is odd because it divides `N = 2kp + 1`
  have hq2 : (2 * k * p + 1).minFac ≠ 2 := by
    intro h
    rw [h] at hqN
    have e : 2 * k * p = 2 * (k * p) := by ring
    omega
  have hqodd : Odd (2 * k * p + 1).minFac := hqprime.odd_of_ne_two hq2
  have h2dvd : 2 ∣ (2 * k * p + 1).minFac - 1 := by
    obtain ⟨j, hj⟩ := hqodd
    exact ⟨j, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by
    rintro rfl
    exact absurd hodd (by decide))
  have h2p : 2 * p ∣ (2 * k * p + 1).minFac - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hdiv
  have hpq : 2 * p + 1 ≤ (2 * k * p + 1).minFac := by
    have := Nat.le_of_dvd (by omega) h2p
    omega
  have hsq : (2 * p + 1) ^ 2 ≤ (2 * k * p + 1).minFac ^ 2 := Nat.pow_le_pow_left hpq 2
  nlinarith

/-- **Lemma 2, constant-base completeness.** If `N = 2kp + 1` is prime and more than `2k`
integers in `[1, N - 1]` have all their prime factors `≤ b`, then some prime `a ≤ b` passes the
Pocklington test. This is the "too many smooth numbers for a subgroup of order `2k`"
argument. -/
theorem exists_witness {p k b : ℕ} (hk : 0 < k)
    (hN : (2 * k * p + 1).Prime)
    (hΨ : 2 * k < (Nat.smoothNumbersUpTo (2 * k * p) (b + 1)).card) :
    ∃ a, a.Prime ∧ a ≤ b ∧ a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1] ∧
      Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1 := by
  set N := 2 * k * p + 1 with hNdef
  have : Fact N.Prime := ⟨hN⟩
  by_contra hcon
  push Not at hcon
  -- every prime `a ≤ b`, `a < N`, lies in the "bad subgroup" `{x | x ^ (2k) = 1}`
  have key : ∀ a : ℕ, a.Prime → a ≤ b → a < N → (a : ZMod N) ^ (2 * k) = 1 := by
    intro a ha hab haN
    by_contra hne
    have ha0 : (a : ZMod N) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt ha.pos haN
    have hF : a ^ (2 * k * p) ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have := ZMod.pow_card_sub_one_eq_one ha0
      simpa [hNdef] using this
    refine hcon a ha hab hF ?_
    have hpos : 1 ≤ a ^ (2 * k) := Nat.one_le_pow _ _ ha.pos
    have hndvd : ¬ N ∣ a ^ (2 * k) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
      simpa [sub_eq_zero] using hne
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hN).2 hndvd)
  -- hence so does every product of such primes …
  have hlist : ∀ l : List ℕ, (∀ a ∈ l, a.Prime ∧ a ≤ b ∧ a < N) →
      ((l.prod : ℕ) : ZMod N) ^ (2 * k) = 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      have hl := ih (fun x hx => h x (by simp [hx]))
      rw [List.prod_cons, Nat.cast_mul, mul_pow, key a ha.1 ha.2.1 ha.2.2, hl, one_mul]
  -- … that is, every `b`-smooth number up to `N - 1`
  have hsmooth : ∀ y ∈ Nat.smoothNumbersUpTo (2 * k * p) (b + 1),
      (y : ZMod N) ^ (2 * k) = 1 := by
    intro y hy
    obtain ⟨hyle, hys⟩ := Nat.mem_smoothNumbersUpTo.1 hy
    have hy0 : y ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hys
    have := hlist y.primeFactorsList (fun a ha => ?_)
    · rwa [Nat.prod_primeFactorsList hy0] at this
    · refine ⟨Nat.prime_of_mem_primeFactorsList ha, ?_, ?_⟩
      · have := (Nat.mem_smoothNumbers.1 hys).2 a ha
        omega
      · have := Nat.le_of_mem_primeFactorsList ha
        omega
  -- but there are at most `2k` distinct residues with `x ^ (2k) = 1`
  have hinj : Set.InjOn (fun y : ℕ => (y : ZMod N))
      (Nat.smoothNumbersUpTo (2 * k * p) (b + 1) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < N := by have := (Nat.mem_smoothNumbersUpTo.1 hx).1; omega
    have hy' : y < N := by have := (Nat.mem_smoothNumbersUpTo.1 hy).1; omega
    have h := (ZMod.natCast_eq_natCast_iff' x y N).1 hxy
    rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
  have hsub : (Nat.smoothNumbersUpTo (2 * k * p) (b + 1)).image (fun y : ℕ => (y : ZMod N)) ⊆
      Polynomial.nthRootsFinset (2 * k) (1 : ZMod N) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [Polynomial.mem_nthRootsFinset (by positivity)]
    exact hsmooth y hy
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hroots : (Polynomial.nthRootsFinset (2 * k) (1 : ZMod N)).card ≤ 2 * k := by
    classical
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  omega

end ExactPrimes
