/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Counts
public import Mathlib.Tactic.Primality

/-!
# Individual numerical facts of the paper, verified by the kernel

* Section 3.1: the chain `2 → 5 → … → p₀` with the multipliers of the paper, and the fact that
  each multiplier is the smallest possible one (initial terms of OEIS A059411).
* Section 5: `B(128) = q(128)`, the certificate and the number of candidates at 128 bits
  (Table 3), all lengths `2 ≤ n ≤ 140`, and the example in which base 2 does not suffice and
  base 3 is required.

No `native_decide` is used.
-/

@[expose] public section

namespace ExactPrimes

open Mathlib.Tactic.Primality (powMod powMod_def)

/-! ### Section 3.1: the seed chain -/

/-- The links `(p, k)` of the seed chain, starting from 2. -/
def seedLinks : List (ℕ × ℕ) :=
  [(2, 1), (5, 1), (11, 1), (23, 1), (47, 3), (283, 3), (1699, 6), (20389, 6), (244669, 15),
    (7340071, 14), (205521989, 1), (411043979, 6), (4932527749, 30), (295951664941, 8),
    (4735226639057, 24)]

/-- The links are chained: starting from `s`, each `(p, k)` has `p` equal to the current term
and leads to `2kp + 1`; the chain ends at `e`. -/
def linksOK : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | s, [], e => s == e
  | s, (p, k) :: rest, e => (s == p) && linksOK (2 * k * p + 1) rest e

/-- **Section 3.1.** Starting from 2 with the multipliers
`1, 1, 1, 1, 3, 3, 6, 6, 15, 14, 1, 6, 30, 8, 24`, one reaches `p₀` in 15 steps. -/
theorem seedLinks_chain : linksOK 2 seedLinks seed = true := by decide +kernel

/-- Fermat test in base 2: if `2^(N-1) mod N ≠ 1` and `N > 2`, then `N` is not prime. -/
theorem not_prime_of_fermat2 {N : ℕ} (hN : 2 < N) (h : powMod 2 (N - 1) N ≠ 1) : ¬ N.Prime := by
  intro hp
  apply h
  rw [powMod_def]
  have : Fact N.Prime := ⟨hp⟩
  have h2 : ((2 : ℕ) : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) hN
  have h1 := ZMod.pow_card_sub_one_eq_one h2
  have h3 : ((2 ^ (N - 1) : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
    push_cast
    exact h1
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
  rwa [Nat.mod_eq_of_lt (by omega : 1 < N)] at h4

/-- Minimality check for a link `(p, k)`: for every `1 ≤ j < k`, the number `2jp + 1` fails
the Fermat test in base 2. -/
def minimalOK (pk : ℕ × ℕ) : Bool :=
  decide (0 < pk.1) &&
    (List.range' 1 (pk.2 - 1)).all
      (fun j => powMod 2 (2 * j * pk.1) (2 * j * pk.1 + 1) != 1)

/-- The minimality check succeeds on every link of the seed chain (kernel evaluation). -/
theorem seedLinks_minimal_check : seedLinks.all minimalOK = true := by decide +kernel

/-- **Section 3.1.** In every link of the seed chain the multiplier is the smallest `k ≥ 1`
for which `2kp + 1` is prime: for every `1 ≤ j < k`, the number `2jp + 1` is composite. -/
theorem seed_multipliers_minimal : ∀ pk ∈ seedLinks, ∀ j, 1 ≤ j → j < pk.2 →
    ¬ (2 * j * pk.1 + 1).Prime := by
  intro pk hpk j hj1 hjk
  have h := List.all_eq_true.1 seedLinks_minimal_check pk hpk
  simp only [minimalOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨hp0, hall⟩ := h
  have hmem : j ∈ List.range' 1 (pk.2 - 1) := by
    rw [List.mem_range'_1]
    omega
  have hf := hall j hmem
  have hpos : 0 < j * pk.1 := Nat.mul_pos hj1 hp0
  have e : 2 * j * pk.1 = 2 * (j * pk.1) := by ring
  refine not_prime_of_fermat2 (by omega) ?_
  rw [Nat.add_sub_cancel]
  exact hf

/-! ### Section 5: values and examples -/

set_option maxRecDepth 100000 in
/-- The full output for `n = 128`: the prime `q(128)` of the paper and its certificate, namely
the 10 triples of the climb followed by the landing triple. The kernel reruns the whole search.
The base is 2 in every triple. -/
theorem Bcert_128 : Bcert 128 = some (170141426337963142862402703992910670807,
    [(227290878674737, 27, 2), (12273707448435799, 36, 2), (883706936287377529, 14, 2),
      (24743794216046570813, 90, 2), (4453882958888382746341, 51, 2),
      (454296061806615040126783, 2, 2), (1817184247226460160507133, 6, 2),
      (21806210966717521926085597, 53, 2), (2311458362472057324165073283, 25, 2),
      (115572918123602866208253664151, 9, 2),
      (2080312526224851591748565954719, 40893237, 2)]) := by
  decide +kernel

/-- `B(128)` returns exactly the prime `q(128)` of the paper. -/
theorem B_128 : B 128 = some 170141426337963142862402703992910670807 := by
  simp [B, Blarge, Bcert_128]

/-- `q(128)` is a prime of exactly 128 bits. -/
theorem q128_spec : Nat.Prime 170141426337963142862402703992910670807 ∧
    2 ^ 127 ≤ 170141426337963142862402703992910670807 ∧
    170141426337963142862402703992910670807 < 2 ^ 128 :=
  B_sound (by norm_num) B_128

set_option maxRecDepth 100000 in
/-- Table 3, row `n = 128`: 372 candidates are examined. -/
theorem candidates_128 : candidates 128 = 372 := by decide +kernel

/-- The prime `p = 430089224920139` of the example in Section 5 (Lucas certificate). -/
theorem base3_p_prime : Nat.Prime 430089224920139 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 7, 239, 367, 373, 938983] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 41, 347] }])

/-- Check for a length `n`: the algorithm returns a result and every triple of the certificate
uses base 2. -/
def lengthOK (n : ℕ) : Bool :=
  match Bcert n with
  | some (_, cert) => cert.all (fun t => t.2.2 == 2)
  | none => false

set_option maxRecDepth 100000 in
/-- The kernel reruns the algorithm for all lengths from 127 to 140. -/
theorem lengths_127_140_check : (List.range' 127 14).all lengthOK = true := by decide +kernel

/-- For `127 ≤ n ≤ 140` the algorithm returns a result (unconditionally) and every triple of
the certificate uses base 2. -/
theorem Bcert_of_le_140 {n : ℕ} (h127 : 127 ≤ n) (h140 : n ≤ 140) :
    ∃ q cert, Bcert n = some (q, cert) ∧ ∀ t ∈ cert, t.2.2 = 2 := by
  have hmem : n ∈ List.range' 127 14 := by
    rw [List.mem_range'_1]
    omega
  have hok := List.all_eq_true.1 lengths_127_140_check n hmem
  unfold lengthOK at hok
  split at hok
  · rename_i q' cert hB
    refine ⟨q', cert, hB, ?_⟩
    intro t ht
    have h := List.all_eq_true.1 hok t ht
    simpa using h
  · simp at hok

/-- **Section 5, "all 139 lengths `2 ≤ n ≤ 140`".** For each of them the algorithm returns a
prime of exactly `n` bits. This is unconditional: for these lengths `H_seed` is not needed,
because the computation is carried out and rechecked by the kernel. -/
theorem all_lengths_le_140 {n : ℕ} (h2 : 2 ≤ n) (h140 : n ≤ 140) :
    ∃ r, B n = some r ∧ r.Prime ∧ 2 ^ (n - 1) ≤ r ∧ r < 2 ^ n := by
  by_cases h126 : n ≤ 126
  · exact ⟨q n, by simp [B, h126], q_spec n h2 h126⟩
  · obtain ⟨q', cert, hB, -⟩ := Bcert_of_le_140 (by omega) h140
    have hBn : B n = some q' := by simp [B, h126, Blarge, hB]
    exact ⟨q', hBn, B_sound h2 hBn⟩

/-- Details of the example in Section 5: `p` has 49 bits, `k = 832 ≤ 49²` and
`N = 2kp + 1`. -/
theorem base3_details : Nat.size 430089224920139 = 49 ∧ 832 ≤ 49 ^ 2 ∧
    2 * 832 * 430089224920139 + 1 = 715668470267111297 := by
  have h1 : 430089224920139 < 2 ^ 49 := by norm_num
  have h2 : 2 ^ 48 ≤ 430089224920139 := by norm_num
  exact ⟨le_antisymm (Nat.size_le.2 h1) (Nat.lt_size.2 h2), by norm_num, by norm_num⟩

/-- **Section 5.** Base 2 does not always suffice: for `p = 430089224920139` and `k = 832`,
the number `N = 715668470267111297` is prime, but `2^1664 ≡ 1 (mod N)`, so base 2 fails test
(2.2); base 3 passes it. -/
theorem base3_example : Nat.Prime 715668470267111297 ∧
    2 ^ 1664 % 715668470267111297 = 1 ∧
    cert22 430089224920139 832 2 = false ∧ cert22 430089224920139 832 3 = true := by
  have hlink : linkCheck 430089224920139 832 3 = true := by decide +kernel
  have hN := prime_of_linkCheck base3_p_prime hlink
  have e : 2 * 832 * 430089224920139 + 1 = 715668470267111297 := by norm_num
  rw [e] at hN
  exact ⟨hN, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ExactPrimes
