/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
module

public import ExactPrimes.SmallTable
public import ExactPrimes.Bounds

/-!
# Certificate, verifier and unconditional soundness of `B(n)`

* `chainOK`, `verifyCert`: the independent verifier of the paper (Step 5 of the proof). It
  checks the 14 fixed seed links starting from 5 and then the recorded links `(p, k, a)`, each
  with a single base.
* `verifyCert_sound`: if the verifier accepts, `q` is a prime of exactly `n` bits. This is
  unconditional: the only external fact used is that 5 is prime.
* `Bcert_verifies`: the certificate returned by `B(n)` (for `n ≥ 127`) always passes the
  verifier.
* `B_sound`: whatever `B n` returns, for `n ≥ 2`, is a prime of exactly `n` bits.

`H_seed` is needed only to guarantee that `B n ≠ none` (`Completeness.lean`).
-/

@[expose] public section

namespace ExactPrimes

/-- A base returned by `findBase` passes test (2.2). -/
theorem findBase_some {bases : List ℕ} {p k a : ℕ} (h : findBase bases p k = some a) :
    cert22 p k a = true := by
  simpa using List.find?_some h

/-- A pair `(k, a)` returned by `scan` lies in the scanned range and passes test (2.2). -/
theorem scan_some {bases : List ℕ} {p : ℕ} : ∀ {c lo k a : ℕ},
    scan bases p lo c = some (k, a) → lo ≤ k ∧ k < lo + c ∧ cert22 p k a = true
  | 0, lo, k, a, h => by simp [scan] at h
  | c + 1, lo, k, a, h => by
    rw [scan] at h
    split at h
    · rename_i a' hfb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, by omega, findBase_some hfb⟩
    · have := scan_some h
      exact ⟨by omega, by omega, this.2.2⟩

/-! ### Certificate and verifier -/

/-- A list of triples `(p, k, a)` is a valid chain from `s` to `e`: each link starts from the
prime reached by the previous one and passes `linkCheck`. -/
def chainOK : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | s, [], e => s == e
  | s, (p, k, a) :: rest, e => (s == p) && linkCheck p k a && chainOK (2 * k * p + 1) rest e

/-- **Certificate verifier.** Checks the fixed seed chain starting from 5, the recorded chain
`cert` from the seed to `q`, and that `q` has exactly `n` bits. -/
def verifyCert (n q : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  chainCheck 5 seedChain && chainOK (chainEnd 5 seedChain) cert q &&
    decide (2 ^ (n - 1) ≤ q) && decide (q < 2 ^ n)

/-- A valid chain starting from a prime ends at a prime. -/
theorem chainOK_sound : ∀ {l : List (ℕ × ℕ × ℕ)} {s e : ℕ}, s.Prime →
    chainOK s l e = true → e.Prime
  | [], s, e, hs, h => by
    simp only [chainOK, beq_iff_eq] at h
    exact h ▸ hs
  | (p, k, a) :: rest, s, e, hs, h => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hr⟩ := h
    exact chainOK_sound (prime_of_linkCheck hs hl) hr

/-- A valid chain remains valid when a link passing `linkCheck` is appended. -/
theorem chainOK_append : ∀ {l : List (ℕ × ℕ × ℕ)} {s p k a : ℕ}, chainOK s l p = true →
    linkCheck p k a = true → chainOK s (l ++ [(p, k, a)]) (2 * k * p + 1) = true
  | [], s, p, k, a, h, hl => by
    simp only [chainOK, beq_iff_eq] at h
    subst h
    simp [chainOK, hl]
  | (p', k', a') :: rest, s, p, k, a, h, hl => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl'⟩, hr⟩ := h
    simp only [List.cons_append, chainOK, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, hl'⟩, chainOK_append hr hl⟩

/-- **Theorem 1, certificate verification (unconditional).** If the verifier accepts the
triple `(n, q, cert)`, then `q` is prime and `2^(n-1) ≤ q < 2^n`. -/
theorem verifyCert_sound {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (h : verifyCert n q cert = true) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hseedc, hch⟩, hlo⟩, hhi⟩ := h
  exact ⟨chainOK_sound (prime_chainEnd (by norm_num) hseedc) hch, hlo, hhi⟩

/-! ### The certificate produced by `B(n)` passes the verifier -/

/-- The seed is positive. -/
theorem seed_pos : 0 < seed := by decide +kernel

/-- Phase 1 records a valid chain, stays above the seed and stops above `L`. -/
theorem climb_chain {Lb s0 : ℕ} : ∀ {fuel p : ℕ} {acc : List (ℕ × ℕ × ℕ)} {p' : ℕ}
    {chain : List (ℕ × ℕ × ℕ)}, seed ≤ p → chainOK s0 acc.reverse p = true →
    climb Lb fuel p acc = some (p', chain) → chainOK s0 chain p' = true ∧ seed ≤ p' ∧ Lb ≤ p'
  | 0, p, acc, p', chain, _, _, h => by simp [climb] at h
  | fuel + 1, p, acc, p', chain, hseed, hc, h => by
    rw [climb] at h
    split_ifs at h with hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, hseed, hL⟩
    · split at h
      · rename_i k a hs
        obtain ⟨hk1, hk2, hcert⟩ := scan_some hs
        have hk2' : k < 1 + Nat.size p ^ 2 := hk2
        have h2k : 2 * k < p := two_mul_lt_of_le_sq hseed (by omega)
        have hlink : linkCheck p k a = true := linkCheck_iff.2 ⟨by omega, h2k, hcert⟩
        have hpk : p ≤ 2 * k * p := by nlinarith
        refine climb_chain (by omega) ?_ h
        rw [List.reverse_cons]
        exact chainOK_append hc hlink
      · simp at h

/-- The landing link is valid and lands on exactly `n` bits. This also shows that `2k < p`
always holds in Phase 2, because `2k < 4D < L ≤ p`. -/
theorem landing_link {n p k a : ℕ} (hn : 127 ≤ n) (hL : L n ≤ p)
    (h : landing n p = some (k, a)) :
    linkCheck p k a = true ∧ 2 ^ (n - 1) ≤ 2 * k * p + 1 ∧ 2 * k * p + 1 < 2 ^ n := by
  have h4D := four_D_lt_L hn
  have hp0 : 0 < p := by omega
  have hA0 : 0 < 2 ^ (n - 2) := by positivity
  have hpowA : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpown : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hn2 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn2]
    rw [pow_add]
    ring
  unfold landing at h
  obtain ⟨hk1, hk2, hcert⟩ := scan_some h
  -- `k ≥ ⌈2^(n-2) / p⌉`, hence `k p ≥ 2^(n-2)`
  have hA : 2 ^ (n - 2) ≤ k * p := by
    by_contra hlt
    have h1 : k * p + p ≤ 2 ^ (n - 2) + p - 1 := by omega
    have h2 : k + 1 ≤ (2 ^ (n - 2) + p - 1) / p := by
      rw [Nat.le_div_iff_mul_le hp0]
      linarith
    omega
  -- `k ≤ ⌊(2^(n-1) - 1) / p⌋`, hence `k p ≤ 2^(n-1) - 1`
  have hk3 : k ≤ (2 ^ (n - 1) - 1) / p := by
    have := Nat.min_le_left ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2)
    omega
  have hkp : k * p ≤ 2 ^ (n - 1) - 1 := (Nat.le_div_iff_mul_le hp0).1 hk3
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    omega)
  -- `2k < 4D < L ≤ p`
  have hAD : 2 ^ (n - 2) ≤ D n * p :=
    (le_D_mul_L (n := n) (by omega)).trans (Nat.mul_le_mul_left _ hL)
  have hkD : k < 2 * D n := by
    have hlt : k * p < 2 * D n * p := by
      have e7 : 2 * D n * p = 2 * (D n * p) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e : 2 * k * p = 2 * (k * p) := by ring
  exact ⟨linkCheck_iff.2 ⟨hk0, by omega, hcert⟩, by omega, by omega⟩

/-- **The certificate of `B(n)` is always valid** (`n ≥ 127`, unconditionally). -/
theorem Bcert_verifies {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : Bcert n = some (q, cert)) : verifyCert n q cert = true := by
  unfold Bcert at h
  split at h
  · simp at h
  · rename_i p chain hc
    split at h
    · simp at h
    · rename_i k a hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hch, -, hLp⟩ :=
        climb_chain (s0 := seed) (acc := []) le_rfl (by simp [chainOK]) hc
      obtain ⟨hlink, hlo, hhi⟩ := landing_link hn hLp hl
      simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨seedChain_check, ?_⟩, hlo⟩, hhi⟩
      rw [seedChain_end]
      exact chainOK_append hch hlink

/-- Unconditional soundness of Steps 2–4 (`n ≥ 127`). -/
theorem Blarge_sound {n q : ℕ} (hn : 127 ≤ n) (h : Blarge n = some q) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  simp only [Blarge, Option.map_eq_some_iff] at h
  obtain ⟨⟨q', cert⟩, hB, rfl⟩ := h
  exact verifyCert_sound (Bcert_verifies hn hB)

/-- **Theorem 1, unconditional part.** For every `n ≥ 2`, if `B n` returns `q`, then `q` is
prime and has exactly `n` bits: `2^(n-1) ≤ q < 2^n`. -/
theorem B_sound {n q : ℕ} (hn : 2 ≤ n) (h : B n = some q) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  unfold B at h
  split_ifs at h with h126
  · simp only [Option.some.injEq] at h
    subst h
    exact q_spec n hn h126
  · exact Blarge_sound (by omega) h

end ExactPrimes
