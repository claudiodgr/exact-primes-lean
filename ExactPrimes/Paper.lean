/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Main
public import ExactPrimes.Examples

/-!
# The statements of the paper, one by one

This is the file to compare line by line with the PDF of

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or
> GRH*, preprint, version 1.0, Zenodo, 2026, DOI 10.5281/zenodo.24988586.

Each statement has the same hypotheses and the same conclusion as in the paper, and carries the
same number. The proofs refer to the lemmas developed in the other files.

Notation:

* `Psi Y b` is `Ψ(Y, b)`: the number of integers `m` with `1 ≤ m ≤ Y` all of whose prime factors
  are `≤ b` (see `psi_def`);
* `Nat.primesBelow (b + 1)` is the set of primes `≤ b`, that is `r₁ < … < r_t`;
* `⌈X⌉₊` is the ceiling, `Real.log` is `ln`, `Real.logb 2` is `log₂`;
* `B n = some q` means "Algorithm `B(n)` terminates and returns `q`".

Not formalized: the costs in bit operations (`O(n⁴ M(n))`, `O(n² M(n))`), the approximate values
and numerical censuses of Remark 3 and Section 5 (of the generated lengths, those up to 140 are
verified; of Table 3, the row `n = 128`), Table 1, and the whole of Section 6.
-/

@[expose] public section

namespace ExactPrimes.Paper

open ExactPrimes

/-! ## Section 2. Smooth-number bounds and constant-base certification -/

/-- Definition of `Ψ(Y, b)`: the number of positive integers `≤ Y` (including 1) all of whose
prime factors are `≤ b`. -/
theorem psi_def {Y b m : ℕ} :
    m ∈ Nat.smoothNumbersUpTo Y (b + 1) ↔ 1 ≤ m ∧ m ≤ Y ∧ ∀ r, r.Prime → r ∣ m → r ≤ b :=
  mem_smoothNumbersUpTo_iff

/-- **Lemma 1** (simplex lower bound; Konyagin–Pomerance, Lemma 2.2), equation (2.1).
Let `r₁ < … < r_t` be all the primes up to `b`. For every real `X > 1`,
`Ψ(⌈X⌉ - 1, b) ≥ (ln X)^t / (t! ∏ ln rᵢ)`. -/
theorem lemma1 (b : ℕ) (X : ℝ) (hX : 1 < X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi (⌈X⌉₊ - 1) b : ℝ) :=
  simplex_bound_lt b X hX

/-- **Lemma 1, integer case.** For every integer `X ≥ 2`, the left-hand side of (2.1) is
`Ψ(X - 1, b)`. -/
theorem lemma1_integer (b X : ℕ) (hX : 2 ≤ X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi (X - 1) b : ℝ) := by
  have h := simplex_bound_lt b (X : ℝ) (by exact_mod_cast hX)
  rwa [Nat.ceil_natCast] at h

/-- **Remark 1.** For `X = 5/2` and `b = 2`: `Ψ(3/2, 2) = Ψ(1, 2) = 1 < log₂(5/2)`, whereas
`Ψ(⌈5/2⌉ - 1, 2) = Ψ(2, 2) = 2`. -/
theorem remark1 : Psi 1 2 = 1 ∧ (1 : ℝ) < Real.logb 2 (5 / 2) ∧
    ⌈(5 / 2 : ℝ)⌉₊ - 1 = 2 ∧ Psi 2 2 = 2 := by
  have hceil : ⌈(5 / 2 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨by decide +kernel, ?_, by omega, by decide +kernel⟩
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

/-- **Lemma 2** (constant-base Pocklington criterion), with test (2.2). Let `p` be an odd
prime, `k ≥ 1`, `N = 2kp + 1`, and `b < N` a prime. If `2k < p` and `Ψ(N - 1, b) > 2k`, then `N`
is prime if and only if there is a prime `a ≤ b` with
`a^(N-1) ≡ 1 (mod N)` and `gcd(a^(2k) - 1, N) = 1`.

The hypotheses "`p` odd" and "`b` prime, `b < N`" are kept for fidelity to the text; the proof
does not use them. -/
theorem lemma2 {p k b : ℕ} (hp : p.Prime) (_hodd : Odd p) (hk : 1 ≤ k) (_hb : b.Prime)
    (_hbN : b < 2 * k * p + 1) (hkp : 2 * k < p) (hΨ : 2 * k < Psi (2 * k * p) b) :
    (2 * k * p + 1).Prime ↔
      ∃ a, a.Prime ∧ a ≤ b ∧ a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1] ∧
        Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1 :=
  ⟨fun hN => exists_witness hk hN hΨ,
    fun ⟨_, _, _, h1, h2⟩ => prime_of_pocklington hp hk hkp h1 h2⟩

/-- **Remark 2(a).** For odd `p`, the soundness of (2.2) holds up to `k ≤ 2p`. -/
theorem remark2a {p k a : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) (hkp : k ≤ 2 * p)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) : (2 * k * p + 1).Prime :=
  prime_of_pocklington_odd hp hodd hk hkp h1 h2

/-- **Remark 2(b).** The list of bases must contain all primes up to `b`: with the single base
17, for `p = 7`, `k = 2`, `N = 29` (a prime), the test fails, because `17⁴ ≡ 1 (mod 29)`. -/
theorem remark2b : (2 * 2 * 7 + 1).Prime ∧ 17 ^ (2 * 2) % (2 * 2 * 7 + 1) = 1 ∧
    Nat.gcd (17 ^ (2 * 2) - 1) (2 * 2 * 7 + 1) ≠ 1 :=
  ⟨by norm_num, by norm_num, by decide⟩

/-- **Corollary 1(1).** For every integer `m ≥ 45`: `Ψ(2^m - 1, 5) > 2m²` and
`2m² < 2^(m-1)`. -/
theorem corollary1_part1 {m : ℕ} (hm : 45 ≤ m) :
    2 * m ^ 2 < Psi (2 ^ m - 1) 5 ∧ 2 * m ^ 2 < 2 ^ (m - 1) :=
  ⟨threshold_B3 hm, two_mul_sq_lt_two_pow (by omega)⟩

/-- **Corollary 1(2).** For every integer `n ≥ 127`: `Ψ(2^(n-1) - 1, 23) > 8n²(n² + 1)`. -/
theorem corollary1_part2 {n : ℕ} (hn : 127 ≤ n) :
    8 * n ^ 2 * (n ^ 2 + 1) < Psi (2 ^ (n - 1) - 1) 23 :=
  threshold_B9 hn

/-! ## Section 3. Seed chain, hypothesis `H_seed`, and Algorithm `B(n)` -/

/-- **Section 3.1.** `p₀ = 227 290 878 674 737` has 48 bits and is prime. -/
theorem seed_facts : seed = 227290878674737 ∧ Nat.size seed = 48 ∧ seed.Prime :=
  ⟨rfl, seed_size, seed_prime⟩

/-- **Section 3.1.** Starting from 2, the multipliers
`1, 1, 1, 1, 3, 3, 6, 6, 15, 14, 1, 6, 30, 8, 24` lead to `p₀` in 15 steps, and each multiplier
is the smallest `k ≥ 1` for which `2kp + 1` is prime. -/
theorem seed_chain : linksOK 2 seedLinks seed = true ∧
    ∀ pk ∈ seedLinks, ∀ j, 1 ≤ j → j < pk.2 → ¬ (2 * j * pk.1 + 1).Prime :=
  ⟨seedLinks_chain, seed_multipliers_minimal⟩

/-- **Section 3.1.** The primality of 5 is checked directly; the remaining 14 links satisfy
`2k < p` and are certified by test (2.2) with base `a = 2`. -/
theorem seed_chain_certified : Nat.Prime 5 ∧ seedChain.length = 14 ∧
    (∀ ka ∈ seedChain, ka.2 = 2) ∧ chainCheck 5 seedChain = true ∧
    chainEnd 5 seedChain = seed :=
  ⟨by norm_num, rfl, by decide, seedChain_check, seedChain_end⟩

/-- **Hypothesis 1 (`H_seed`)**, written out in full. With `W(p) = 2p (log₂ p)²` and
`U(p) = p (log₂ p)⁵`: for every prime `p ≥ p₀` and every real `X ∈ [2p, U(p)]`, the interval
`(X, X + W(p)]` contains at least one prime `q ≡ 1 (mod 2p)`. -/
theorem hypothesis1_iff : HSeed ↔
    ∀ p : ℕ, p.Prime → 227290878674737 ≤ p → ∀ X : ℝ, 2 * (p : ℝ) ≤ X →
      X ≤ p * Real.logb 2 p ^ 5 →
      ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD 2 * p] ∧ X < q ∧ (q : ℝ) ≤ X + 2 * p * Real.logb 2 p ^ 2 :=
  Iff.rfl

/-- **Remark 3.** The unrestricted statement, for all primes `p ≥ 3`, is false: for `p = 5`
and `X = 331`, the five integers `≡ 1 (mod 10)` in the window are all composite. -/
theorem remark3 : ¬ HAP ∧ 341 = 11 * 31 ∧ 351 = 3 ^ 3 * 13 ∧ 361 = 19 ^ 2 ∧ 371 = 7 * 53 ∧
    381 = 3 * 127 :=
  ⟨not_HAP, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Section 3.3, Step 1.** The 125-entry table for `2 ≤ n ≤ 126`: every entry is a prime of
exactly `n` bits, and the table is the one produced by the reference rule. -/
theorem table_facts :
    (∀ n, 2 ≤ n → n ≤ 126 → (q n).Prime ∧ 2 ^ (n - 1) ≤ q n ∧ q n < 2 ^ n) ∧
      (List.range' 2 125).all smallRuleOK = true :=
  ⟨q_spec, q_rule⟩

/-! ## Section 4. Main theorem -/

/-- **Theorem 1, main statement.** Assume `H_seed`. For every integer `n ≥ 2`, Algorithm
`B(n)` terminates and returns a prime `q` with `2^(n-1) ≤ q < 2^n`. -/
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n :=
  main_theorem h hn

/-- **Theorem 1, primality certificate** (`n ≥ 127`). The returned prime comes with the chain
of triples `(pᵢ, kᵢ, aᵢ)`, which passes the verifier. -/
theorem theorem1_certificate (h : HSeed) {n : ℕ} (hn : 127 ≤ n) :
    ∃ q cert, Bcert n = some (q, cert) ∧ B n = some q ∧ verifyCert n q cert = true := by
  obtain ⟨q, hq⟩ := Blarge_complete h hn
  have hq' := hq
  simp only [Blarge, Option.map_eq_some_iff] at hq'
  obtain ⟨⟨q', cert⟩, hB, rfl⟩ := hq'
  refine ⟨q', cert, hB, ?_, Bcert_verifies hn hB⟩
  unfold B
  simp only [show ¬ n ≤ 126 by omega, ↓reduceIte]
  exact hq

/-- **Theorem 1, unconditional verification of the certificate.** If the verifier accepts,
`q` is a prime of exactly `n` bits. No hypothesis is used. -/
theorem theorem1_verification {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)}
    (h : verifyCert n q cert = true) : q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n :=
  verifyCert_sound h

/-- **Theorem 1, Step 5: the `O(n)` recorded links.** The returned certificate contains at
most `n - 48` triples: the seed has 48 bits and each step adds at least one. The verifier
therefore checks the 14 fixed seed links and at most `n - 48` recorded links, with a single base
each. Unconditional. -/
theorem theorem1_certificate_length {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : Bcert n = some (q, cert)) : cert.length ≤ n - 48 :=
  Bcert_length_le hn h

/-- **Theorem 1, counts** (`n ≥ 127`, unconditional). Generation examines fewer than `n³`
candidates and performs at most `3n³ + 9n²` modular exponentiations. -/
theorem theorem1_counts {n : ℕ} (hn : 127 ≤ n) :
    candidates n < n ^ 3 ∧ modPowers n ≤ 3 * n ^ 3 + 9 * n ^ 2 :=
  ⟨candidates_lt hn, modPowers_le hn⟩

/-- **Theorem 1, all candidates are `< 2^n`.** In Phase 1 (`p < L`, `k ≤ (bit p)²`) and in
Phase 2 (`k ≤ ⌊(2^(n-1) - 1) / p⌋`). -/
theorem theorem1_candidates_lt {n p k : ℕ} (hn : 2 ≤ n) (hp0 : 0 < p) :
    (p < L n → k ≤ bit p ^ 2 → 2 * k * p + 1 < 2 ^ n) ∧
      (k ≤ (2 ^ (n - 1) - 1) / p → 2 * k * p + 1 < 2 ^ n) :=
  ⟨fun hlt hk => phase1_candidate_lt hn hp0 hlt hk,
    fun hk => phase2_candidate_lt (by omega) hp0 hk⟩

/-- **Equation (4.1).** For `n ≥ 127`: `log₂ D < n/4` and
`L ≥ A_n > 2^(3n/4 - 2) > p₀`, `4D < L`, `L < 2^(n-2)`.

The inequalities with fractional exponents are written over the integers by raising to the
fourth power: `log₂ D < n/4` is `D⁴ < 2^n`; `L > 2^(3n/4 - 2)` is `2^(3n-8) < L⁴`;
`2^(3n/4 - 2) > p₀` is `p₀⁴ < 2^(3n-8)`. -/
theorem eq_4_1 {n : ℕ} (hn : 127 ≤ n) :
    D n ^ 4 < 2 ^ n ∧ 2 ^ (3 * n - 8) < L n ^ 4 ∧ seed ^ 4 < 2 ^ (3 * n - 8) ∧ seed < L n ∧
      4 * D n < L n ∧ L n < 2 ^ (n - 2) :=
  ⟨D_pow_four_lt hn, two_pow_lt_L_pow_four hn, seed_pow_four_lt hn, seed_lt_L hn,
    four_D_lt_L hn, L_lt hn⟩

/-- **Equation (4.2).** The prime `p_r` reached by Phase 1 satisfies
`L ≤ p_r < 2^(n-2) / (n² + 1)`. -/
theorem eq_4_2 {n p : ℕ} {chain : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : climb (L n) n seed [] = some (p, chain)) :
    L n ≤ p ∧ p * (n ^ 2 + 1) < 2 ^ (n - 2) :=
  ExactPrimes.eq_4_2 hn h

/-- **Equation (4.3).** `6 ∑_{m=1}^{n-1} m² + 18n² < 2n³ + 18n² ≤ 3n³ + 9n²` (for `n ≥ 9`). -/
theorem eq_4_3 {n : ℕ} (hn : 9 ≤ n) :
    6 * ∑ m ∈ Finset.Ico 1 n, m ^ 2 + 18 * n ^ 2 < 2 * n ^ 3 + 18 * n ^ 2 ∧
      2 * n ^ 3 + 18 * n ^ 2 ≤ 3 * n ^ 3 + 9 * n ^ 2 :=
  ExactPrimes.eq_4_3 hn

/-! ## Section 5. Reported values -/

/-- **Section 5.** `q(64) = 9 223 372 646 902 029 691` (from the table) and
`q(128) = 170 141 426 337 963 142 862 402 703 992 910 670 807` (from the algorithm). -/
theorem section5_values : B 64 = some 9223372646902029691 ∧
    B 128 = some 170141426337963142862402703992910670807 := by
  refine ⟨?_, B_128⟩
  unfold B
  simp only [show (64 : ℕ) ≤ 126 by norm_num, ↓reduceIte, q_64]

/-- **Table 3, row `n = 128`.** 10 + 1 steps, 372 candidates, base `a = 2` on every link. -/
theorem table3_128 : candidates 128 = 372 ∧
    (Bcert 128).map (fun x => x.2.length) = some 11 ∧
    (Bcert 128).map (fun x => x.2.all (fun t => t.2.2 == 2)) = some true := by
  refine ⟨candidates_128, ?_, ?_⟩ <;> rw [Bcert_128] <;> rfl

/-- **Section 5, all 139 lengths `2 ≤ n ≤ 140`.** For every `2 ≤ n ≤ 140` the algorithm
returns a prime of exactly `n` bits. This is unconditional: for these lengths `H_seed` is not
needed, because the computation is carried out and rechecked by the Lean kernel. -/
theorem section5_all_lengths {n : ℕ} (h2 : 2 ≤ n) (h140 : n ≤ 140) :
    ∃ r, B n = some r ∧ r.Prime ∧ 2 ^ (n - 1) ≤ r ∧ r < 2 ^ n :=
  all_lengths_le_140 h2 h140

/-- **Section 5.** For `127 ≤ n ≤ 140` the certificate exists, passes the verifier and uses
base `a = 2` on every link (unconditional). -/
theorem section5_certificates {n : ℕ} (h127 : 127 ≤ n) (h140 : n ≤ 140) :
    ∃ r cert, Bcert n = some (r, cert) ∧ verifyCert n r cert = true ∧ ∀ t ∈ cert, t.2.2 = 2 := by
  obtain ⟨r, cert, hB, hbase⟩ := Bcert_of_le_140 h127 h140
  exact ⟨r, cert, hB, Bcert_verifies h127 hB, hbase⟩

/-- **Section 5.** Base 2 does not suffice in general: for the 49-bit prime
`p = 430089224920139` and `k = 832 ≤ 49²`, the number `N = 2kp + 1 = 715668470267111297` is
prime with `2^1664 ≡ 1 (mod N)`; base 3 is required. -/
theorem section5_base3 : Nat.Prime 430089224920139 ∧ Nat.size 430089224920139 = 49 ∧
    832 ≤ 49 ^ 2 ∧ 2 * 832 * 430089224920139 + 1 = 715668470267111297 ∧
    Nat.Prime 715668470267111297 ∧ 2 ^ 1664 % 715668470267111297 = 1 ∧
    cert22 430089224920139 832 2 = false ∧ cert22 430089224920139 832 3 = true :=
  ⟨base3_p_prime, base3_details.1, base3_details.2.1, base3_details.2.2, base3_example⟩

end ExactPrimes.Paper
