/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.Soundness

/-!
# Counts in Theorem 1: candidates and modular exponentiations

An instrumented version of the algorithm: the same functions, which additionally count
* the **candidates** `N = 2kp + 1` examined (one multiplier `k` is one candidate);
* the **base trials** (one test (2.2) with one base is one trial).

As in the paper, each base trial costs two modular exponentiations (`a^(2k) mod N` and its
`p`-th power), hence `modPowers n = 2 · baseTrials n`.

Results (for `n ≥ 127`, unconditional):

* `BcertC_fst`: the instrumented version returns exactly the same result as `Bcert`;
* `candidates_lt`: fewer than `n³` candidates;
* `modPowers_le`: at most `3n³ + 9n²` modular exponentiations;
* `phase1_candidate_lt`, `phase2_candidate_lt`: every candidate is `< 2^n`;
* `Bcert_length_le`: the certificate has at most `n - 48` triples.

The cost in bit operations (`O(n⁴ M(n))`) is not formalized.
-/

@[expose] public section

namespace ExactPrimes

open Finset

/-! ### Instrumented versions -/

/-- `findBase` together with the number of bases tried. -/
def findBaseC : List ℕ → ℕ → ℕ → Option ℕ × ℕ
  | [], _, _ => (none, 0)
  | a :: as, p, k =>
    match cert22 p k a with
    | true => (some a, 1)
    | false => ((findBaseC as p k).1, (findBaseC as p k).2 + 1)

/-- The instrumented `findBaseC` returns the same base as `findBase`. -/
theorem findBaseC_fst (p k : ℕ) : ∀ bases : List ℕ,
    (findBaseC bases p k).1 = findBase bases p k
  | [] => rfl
  | a :: as => by
    have ih := findBaseC_fst p k as
    unfold findBase at ih ⊢
    rw [findBaseC, List.find?_cons]
    cases cert22 p k a
    · simpa using ih
    · rfl

/-- `findBaseC` tries at most as many bases as the list contains. -/
theorem findBaseC_snd_le (p k : ℕ) : ∀ bases : List ℕ,
    (findBaseC bases p k).2 ≤ bases.length
  | [] => by simp [findBaseC]
  | a :: as => by
    have ih := findBaseC_snd_le p k as
    rw [findBaseC]
    cases cert22 p k a
    · simp only [List.length_cons]
      omega
    · simp

/-- `scan` with counters: `(result, candidates examined, base trials)`. -/
def scanC (bases : List ℕ) (p : ℕ) : ℕ → ℕ → Option (ℕ × ℕ) × ℕ × ℕ
  | _, 0 => (none, 0, 0)
  | lo, c + 1 =>
    match (findBaseC bases p lo).1 with
    | some a => (some (lo, a), 1, (findBaseC bases p lo).2)
    | none =>
      ((scanC bases p (lo + 1) c).1, (scanC bases p (lo + 1) c).2.1 + 1,
        (scanC bases p (lo + 1) c).2.2 + (findBaseC bases p lo).2)

/-- The instrumented `scanC` returns the same result as `scan`. -/
theorem scanC_fst {bases : List ℕ} {p : ℕ} : ∀ c lo : ℕ,
    (scanC bases p lo c).1 = scan bases p lo c
  | 0, lo => rfl
  | c + 1, lo => by
    rw [scanC, scan, findBaseC_fst]
    cases findBase bases p lo with
    | some a => rfl
    | none => exact scanC_fst c (lo + 1)

/-- A scan of `c` multipliers examines at most `c` candidates. -/
theorem scanC_cands_le {bases : List ℕ} {p : ℕ} : ∀ c lo : ℕ, (scanC bases p lo c).2.1 ≤ c
  | 0, lo => by simp [scanC]
  | c + 1, lo => by
    have ih := scanC_cands_le (bases := bases) (p := p) c (lo + 1)
    rw [scanC]
    cases (findBaseC bases p lo).1 with
    | some a => simp
    | none =>
      simp only []
      omega

/-- Each candidate examined by a scan costs at most one base trial per base. -/
theorem scanC_trials_le {bases : List ℕ} {p : ℕ} : ∀ c lo : ℕ,
    (scanC bases p lo c).2.2 ≤ bases.length * (scanC bases p lo c).2.1
  | 0, lo => by simp [scanC]
  | c + 1, lo => by
    have ih := scanC_trials_le (bases := bases) (p := p) c (lo + 1)
    have hb := findBaseC_snd_le p lo bases
    rw [scanC]
    cases (findBaseC bases p lo).1 with
    | some a =>
      simp only [mul_one]
      exact hb
    | none =>
      simp only []
      nlinarith

/-- Phase 1 with counters. -/
def climbC (Lb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ
  | 0, _, _ => (none, 0, 0)
  | fuel + 1, p, acc =>
    if Lb ≤ p then (some (p, acc.reverse), 0, 0)
    else
      match (scanC B3 p 1 (bit p ^ 2)).1 with
      | some (k, a) =>
        ((climbC Lb fuel (2 * k * p + 1) ((p, k, a) :: acc)).1,
          (scanC B3 p 1 (bit p ^ 2)).2.1 +
            (climbC Lb fuel (2 * k * p + 1) ((p, k, a) :: acc)).2.1,
          (scanC B3 p 1 (bit p ^ 2)).2.2 +
            (climbC Lb fuel (2 * k * p + 1) ((p, k, a) :: acc)).2.2)
      | none => (none, (scanC B3 p 1 (bit p ^ 2)).2.1, (scanC B3 p 1 (bit p ^ 2)).2.2)

/-- The instrumented `climbC` returns the same result as `climb`. -/
theorem climbC_fst {Lb : ℕ} : ∀ (fuel p : ℕ) (acc : List (ℕ × ℕ × ℕ)),
    (climbC Lb fuel p acc).1 = climb Lb fuel p acc
  | 0, p, acc => rfl
  | fuel + 1, p, acc => by
    rw [climbC, climb]
    split_ifs with hL
    · rfl
    · rw [scanC_fst]
      cases scan B3 p 1 (bit p ^ 2) with
      | none => rfl
      | some ka =>
        obtain ⟨k, a⟩ := ka
        exact climbC_fst fuel _ _

/-- Phase 2 with counters. -/
def landingC (n p : ℕ) : Option (ℕ × ℕ) × ℕ × ℕ :=
  scanC B9 p ((2 ^ (n - 2) + p - 1) / p)
    (min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2) + 1 -
      (2 ^ (n - 2) + p - 1) / p)

/-- The instrumented `landingC` returns the same result as `landing`. -/
theorem landingC_fst (n p : ℕ) : (landingC n p).1 = landing n p := by
  unfold landingC landing
  exact scanC_fst _ _

/-- `Bcert` with counters: `(result, candidates, base trials)`. -/
def BcertC (n : ℕ) : Option (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ :=
  match (climbC (L n) n seed []).1 with
  | none => (none, (climbC (L n) n seed []).2.1, (climbC (L n) n seed []).2.2)
  | some (p, chain) =>
    match (landingC n p).1 with
    | none =>
      (none, (climbC (L n) n seed []).2.1 + (landingC n p).2.1,
        (climbC (L n) n seed []).2.2 + (landingC n p).2.2)
    | some (k, a) =>
      (some (2 * k * p + 1, chain ++ [(p, k, a)]),
        (climbC (L n) n seed []).2.1 + (landingC n p).2.1,
        (climbC (L n) n seed []).2.2 + (landingC n p).2.2)

/-- The instrumented version computes exactly the same result as `Bcert`. -/
theorem BcertC_fst (n : ℕ) : (BcertC n).1 = Bcert n := by
  unfold BcertC Bcert
  rw [climbC_fst]
  cases climb (L n) n seed [] with
  | none => rfl
  | some pc =>
    obtain ⟨p, chain⟩ := pc
    simp only []
    rw [landingC_fst]
    cases landing n p with
    | none => rfl
    | some ka =>
      obtain ⟨k, a⟩ := ka
      rfl

/-- The number of candidates `N = 2kp + 1` examined by `B(n)` (Steps 2–4). -/
def candidates (n : ℕ) : ℕ := (BcertC n).2.1

/-- The number of base trials (tests (2.2)) performed by `B(n)`. -/
def baseTrials (n : ℕ) : ℕ := (BcertC n).2.2

/-- The number of modular exponentiations: two per base trial, as in the paper. -/
def modPowers (n : ℕ) : ℕ := 2 * baseTrials n

/-! ### Bounds -/

/-- `3 ∑_{m < N} m² ≤ N³` (the estimate `∑ m² < n³/3` of Step 5). -/
theorem three_mul_sum_sq_le (N : ℕ) : 3 * ∑ m ∈ range N, m ^ 2 ≤ N ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    rw [sum_range_succ, e]
    omega

/-- In Phase 1 each candidate costs at most three base trials. -/
theorem climbC_trials_le {Lb : ℕ} : ∀ (fuel p : ℕ) (acc : List (ℕ × ℕ × ℕ)),
    (climbC Lb fuel p acc).2.2 ≤ 3 * (climbC Lb fuel p acc).2.1
  | 0, p, acc => by simp [climbC]
  | fuel + 1, p, acc => by
    rw [climbC]
    split_ifs with hL
    · simp
    · have hs := scanC_trials_le (bases := B3) (p := p) (bit p ^ 2) 1
      have hlen : B3.length = 3 := rfl
      rw [hlen] at hs
      cases (scanC B3 p 1 (bit p ^ 2)).1 with
      | none =>
        simp only []
        exact hs
      | some ka =>
        obtain ⟨k, a⟩ := ka
        have ih := climbC_trials_le (Lb := Lb) fuel (2 * k * p + 1) ((p, k, a) :: acc)
        simp only []
        omega

/-- In Phase 1 the bit lengths are strictly increasing and `≤ n - 2`, and at `m` bits at most
`m²` candidates are examined: at most `∑_{m = bit p}^{n-2} m²` in total. -/
theorem climbC_cands_le {n : ℕ} (hn : 2 ≤ n) : ∀ (fuel p : ℕ) (acc : List (ℕ × ℕ × ℕ)),
    0 < p → (climbC (L n) fuel p acc).2.1 ≤ ∑ m ∈ Ico (Nat.size p) (n - 1), m ^ 2
  | 0, p, acc, _ => by simp [climbC]
  | fuel + 1, p, acc, hp0 => by
    rw [climbC]
    split_ifs with hL
    · simp
    · have hlt : p < L n := by omega
      have hpD := mul_D_lt_of_lt_L (n := n) (by omega) hlt
      have hD0 := D_pos (n := n) (by omega)
      have hplt : p < 2 ^ (n - 2) := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hD0) hpD
      have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
      have hsplit : ∑ m ∈ Ico (Nat.size p) (n - 1), m ^ 2 =
          Nat.size p ^ 2 + ∑ m ∈ Ico (Nat.size p + 1) (n - 1), m ^ 2 :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hc : (scanC B3 p 1 (bit p ^ 2)).2.1 ≤ Nat.size p ^ 2 := scanC_cands_le _ _
      have hfst := scanC_fst (bases := B3) (p := p) (bit p ^ 2) 1
      cases h : (scanC B3 p 1 (bit p ^ 2)).1 with
      | none =>
        simp only []
        omega
      | some ka =>
        obtain ⟨k, a⟩ := ka
        rw [h] at hfst
        obtain ⟨hk1, -, -⟩ := scan_some hfst.symm
        have hszpos : 0 < Nat.size p := Nat.size_pos.2 hp0
        have hpge : 2 ^ (Nat.size p - 1) ≤ p := Nat.lt_size.1 (by omega)
        have hpow : 2 ^ Nat.size p = 2 * 2 ^ (Nat.size p - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have h2p : 2 * p ≤ 2 * k * p := by nlinarith
        have hbit : Nat.size p < Nat.size (2 * k * p + 1) := Nat.lt_size.2 (by omega)
        have ih := climbC_cands_le hn fuel (2 * k * p + 1) ((p, k, a) :: acc) (by omega)
        have hsub : ∑ m ∈ Ico (Nat.size (2 * k * p + 1)) (n - 1), m ^ 2 ≤
            ∑ m ∈ Ico (Nat.size p + 1) (n - 1), m ^ 2 :=
          Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hbit)
        simp only []
        omega

/-- Length of the Phase 1 chain: each step increases the bit length by at least one, and the
primes below `L` have at most `n - 2` bits (unconditional). -/
theorem climb_length {n : ℕ} (hn : 2 ≤ n) : ∀ {fuel p : ℕ} {acc : List (ℕ × ℕ × ℕ)} {p' : ℕ}
    {chain : List (ℕ × ℕ × ℕ)}, 0 < p → climb (L n) fuel p acc = some (p', chain) →
    chain.length ≤ acc.length + (n - 1 - Nat.size p)
  | 0, p, acc, p', chain, _, h => by simp [climb] at h
  | fuel + 1, p, acc, p', chain, hp0, h => by
    rw [climb] at h
    split_ifs at h with hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp
    · split at h
      · rename_i k a hs
        obtain ⟨hk1, -, -⟩ := scan_some hs
        have hlt : p < L n := by omega
        have hpD := mul_D_lt_of_lt_L (n := n) (by omega) hlt
        have hD0 := D_pos (n := n) (by omega)
        have hplt : p < 2 ^ (n - 2) := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hD0) hpD
        have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
        have hszpos : 0 < Nat.size p := Nat.size_pos.2 hp0
        have hpge : 2 ^ (Nat.size p - 1) ≤ p := Nat.lt_size.1 (by omega)
        have hpow : 2 ^ Nat.size p = 2 * 2 ^ (Nat.size p - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have h2p : 2 * p ≤ 2 * k * p := by nlinarith
        have hbit : Nat.size p < Nat.size (2 * k * p + 1) := Nat.lt_size.2 (by omega)
        have ih := climb_length hn (by omega : 0 < 2 * k * p + 1) h
        simp only [List.length_cons] at ih
        omega
      · simp at h

/-- **Length of the certificate** (Step 5 of Theorem 1, "the `O(n)` recorded links"): the
returned certificate contains at most `n - 48` triples, because the seed has 48 bits and each
step adds at least one. Unconditional. -/
theorem Bcert_length_le {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : Bcert n = some (q, cert)) : cert.length ≤ n - 48 := by
  unfold Bcert at h
  split at h
  · simp at h
  · rename_i p chain hc
    split at h
    · simp at h
    · rename_i k a hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hlen := climb_length (n := n) (by omega) seed_pos hc
      rw [seed_size] at hlen
      simp only [List.length_nil, List.length_append, List.length_cons] at hlen ⊢
      omega

/-- The invariant `p (n² + 1) < 2^(n-2)` is preserved along the climb (unconditional). -/
theorem climb_inv {n : ℕ} (hn : 2 ≤ n) : ∀ {fuel p : ℕ} {acc : List (ℕ × ℕ × ℕ)} {p' : ℕ}
    {chain : List (ℕ × ℕ × ℕ)}, 0 < p → p * (n ^ 2 + 1) < 2 ^ (n - 2) →
    climb (L n) fuel p acc = some (p', chain) → 0 < p' ∧ p' * (n ^ 2 + 1) < 2 ^ (n - 2)
  | 0, p, acc, p', chain, _, _, h => by simp [climb] at h
  | fuel + 1, p, acc, p', chain, hp0, hinv, h => by
    rw [climb] at h
    split_ifs at h with hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨hp0, hinv⟩
    · split at h
      · rename_i k a hs
        obtain ⟨hk1, hk2, -⟩ := scan_some hs
        have hk2' : k < 1 + Nat.size p ^ 2 := hk2
        exact climb_inv hn (by omega) (next_inv hn hp0 (by omega) (by omega)) h
      · simp at h

/-- In Phase 2 at most `(bit p)² + 1` candidates are examined. -/
theorem landingC_cands_le (n p : ℕ) : (landingC n p).2.1 ≤ Nat.size p ^ 2 + 1 := by
  unfold landingC
  have h := scanC_cands_le (bases := B9) (p := p)
    (min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2) + 1 -
      (2 ^ (n - 2) + p - 1) / p) ((2 ^ (n - 2) + p - 1) / p)
  have hmin := Nat.min_le_right ((2 ^ (n - 1) - 1) / p)
    ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2)
  have e : bit p ^ 2 = Nat.size p ^ 2 := rfl
  omega

/-- In Phase 2 each candidate costs at most nine base trials. -/
theorem landingC_trials_le (n p : ℕ) : (landingC n p).2.2 ≤ 9 * (landingC n p).2.1 := by
  unfold landingC
  have h := scanC_trials_le (bases := B9) (p := p)
    (min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2) + 1 -
      (2 ^ (n - 2) + p - 1) / p) ((2 ^ (n - 2) + p - 1) / p)
  have hlen : B9.length = 9 := rfl
  rw [hlen] at h
  exact h

/-- Decomposition of the counts: `c₁` candidates in Phase 1, `c₂` in Phase 2. -/
theorem counts_aux {n : ℕ} (hn : 127 ≤ n) : ∃ c1 c2 : ℕ, candidates n = c1 + c2 ∧
    baseTrials n ≤ 3 * c1 + 9 * c2 ∧ 3 * c1 ≤ (n - 1) ^ 3 ∧ c2 ≤ (n - 2) ^ 2 + 1 := by
  have hc1 := climbC_cands_le (n := n) (by omega) n seed [] seed_pos
  have hsub : ∑ m ∈ Ico (Nat.size seed) (n - 1), m ^ 2 ≤ ∑ m ∈ range (n - 1), m ^ 2 := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le _))
  have h3 := three_mul_sum_sq_le (n - 1)
  have ht1 := climbC_trials_le (Lb := L n) n seed []
  have hfst := climbC_fst (Lb := L n) n seed []
  unfold candidates baseTrials BcertC
  cases h : (climbC (L n) n seed []).1 with
  | none =>
    refine ⟨(climbC (L n) n seed []).2.1, 0, ?_, ?_, by omega, by omega⟩
    · simp
    · simp only []
      omega
  | some pc =>
    obtain ⟨p, chain⟩ := pc
    rw [h] at hfst
    obtain ⟨hp0, hinv⟩ := climb_inv (n := n) (by omega) seed_pos (seed_inv hn) hfst.symm
    have hplt : p < 2 ^ (n - 2) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by positivity)) hinv
    have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
    have hsq : Nat.size p ^ 2 ≤ (n - 2) ^ 2 := Nat.pow_le_pow_left hsz 2
    have hc2 := landingC_cands_le n p
    have ht2 := landingC_trials_le n p
    simp only []
    refine ⟨(climbC (L n) n seed []).2.1, (landingC n p).2.1, ?_, ?_, by omega, by omega⟩
    · cases (landingC n p).1 with
      | none => rfl
      | some ka =>
        obtain ⟨k, a⟩ := ka
        rfl
    · cases (landingC n p).1 with
      | none =>
        simp only []
        omega
      | some ka =>
        obtain ⟨k, a⟩ := ka
        simp only []
        omega

/-- **Theorem 1, number of candidates.** `B(n)` examines fewer than `n³` candidates. -/
theorem candidates_lt {n : ℕ} (hn : 127 ≤ n) : candidates n < n ^ 3 := by
  obtain ⟨c1, c2, hc, -, h1, h2⟩ := counts_aux hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have e1 : j + 2 - 1 = j + 1 := by omega
  have e2 : j + 2 - 2 = j := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [hc]
  nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

/-- **Theorem 1, number of modular exponentiations** (equation (4.3)): at most
`3n³ + 9n²`. -/
theorem modPowers_le {n : ℕ} (hn : 127 ≤ n) : modPowers n ≤ 3 * n ^ 3 + 9 * n ^ 2 := by
  obtain ⟨c1, c2, -, ht, h1, h2⟩ := counts_aux hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have e1 : j + 2 - 1 = j + 1 := by omega
  have e2 : j + 2 - 2 = j := by omega
  rw [e1] at h1
  rw [e2] at h2
  unfold modPowers
  nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

/-- **All Phase 1 candidates are `< 2^n`.** -/
theorem phase1_candidate_lt {n p k : ℕ} (hn : 2 ≤ n) (hp0 : 0 < p) (hlt : p < L n)
    (hk : k ≤ bit p ^ 2) : 2 * k * p + 1 < 2 ^ n := by
  have h := next_inv hn hp0 hlt hk
  have h1 : 2 * k * p + 1 ≤ (2 * k * p + 1) * (n ^ 2 + 1) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **All Phase 2 candidates are `< 2^n`.** -/
theorem phase2_candidate_lt {n p k : ℕ} (hn : 1 ≤ n) (hp0 : 0 < p)
    (hk : k ≤ (2 ^ (n - 1) - 1) / p) : 2 * k * p + 1 < 2 ^ n := by
  have hkp : k * p ≤ 2 ^ (n - 1) - 1 := (Nat.le_div_iff_mul_le hp0).1 hk
  have hpos : 0 < 2 ^ (n - 1) := by positivity
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have e : 2 * k * p = 2 * (k * p) := by ring
  omega

/-! ### The numbered formulas (4.2) and (4.3) of the paper -/

/-- **Equation (4.2).** The prime `p_r` at which Phase 1 stops satisfies
`L ≤ p_r < 2^(n-2) / (n² + 1)` (unconditional). -/
theorem eq_4_2 {n p : ℕ} {chain : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : climb (L n) n seed [] = some (p, chain)) :
    L n ≤ p ∧ p * (n ^ 2 + 1) < 2 ^ (n - 2) := by
  obtain ⟨-, -, hL⟩ := climb_chain (s0 := seed) (acc := []) le_rfl (by simp [chainOK]) h
  exact ⟨hL, (climb_inv (n := n) (by omega) seed_pos (seed_inv hn) h).2⟩

/-- `6 ∑_{m < n} m² + 3n² = 2n³ + n`. -/
theorem six_mul_sum_sq (n : ℕ) : 6 * ∑ m ∈ range n, m ^ 2 + 3 * n ^ 2 = 2 * n ^ 3 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    have e2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [sum_range_succ, e1, e2]
    omega

/-- **Equation (4.3).** `6 ∑_{m=1}^{n-1} m² + 18n² < 2n³ + 18n² ≤ 3n³ + 9n²` for `n ≥ 9`. -/
theorem eq_4_3 {n : ℕ} (hn : 9 ≤ n) :
    6 * ∑ m ∈ Ico 1 n, m ^ 2 + 18 * n ^ 2 < 2 * n ^ 3 + 18 * n ^ 2 ∧
      2 * n ^ 3 + 18 * n ^ 2 ≤ 3 * n ^ 3 + 9 * n ^ 2 := by
  have h6 := six_mul_sum_sq n
  have hsplit : ∑ m ∈ range n, m ^ 2 = 0 ^ 2 + ∑ m ∈ Ico 1 n, m ^ 2 := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hn3 : 9 * n ^ 2 ≤ n ^ 3 := by nlinarith
  constructor
  · rw [hsplit] at h6
    omega
  · omega

end ExactPrimes
