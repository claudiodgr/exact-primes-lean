import Mathlib
import ExactPrimes.Algorithm

/-!
# Correttezza incondizionata di `B(n)`

Qualunque cosa `B n` restituisca è un primo di esattamente `n` bit: **senza alcuna ipotesi**.
È la metà "verifica del certificato" del Teorema 1; `H_seed` serve solo a garantire che
`B n ≠ none` (file `Main.lean`).
-/

namespace ExactPrimes

theorem findBase_some {bases : List ℕ} {p k a : ℕ} (h : findBase bases p k = some a) :
    linkCheck p k a = true := by
  simpa using List.find?_some h

theorem scan_some {bases : List ℕ} {p : ℕ} : ∀ {c lo k a : ℕ},
    scan bases p lo c = some (k, a) → lo ≤ k ∧ k < lo + c ∧ linkCheck p k a = true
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

/-- La fase 1 conserva la primalità. -/
theorem climb_prime {Lb : ℕ} : ∀ {fuel p : ℕ} {acc : List (ℕ × ℕ × ℕ)} {p' : ℕ}
    {chain : List (ℕ × ℕ × ℕ)}, p.Prime → climb Lb fuel p acc = some (p', chain) → p'.Prime
  | 0, p, acc, p', chain, _, h => by simp [climb] at h
  | fuel + 1, p, acc, p', chain, hp, h => by
    rw [climb] at h
    split_ifs at h with hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hp
    · split at h
      · rename_i k a hs
        exact climb_prime (prime_of_linkCheck hp (scan_some hs).2.2) h
      · simp at h

/-- **Teorema 1, parte incondizionata.** Se `B n` restituisce `q`, allora `q` è primo e ha
esattamente `n` bit: `2^(n-1) ≤ q < 2^n`. -/
theorem B_sound {n q : ℕ} (hn : 2 ≤ n) (h : B n = some q) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  simp only [B, Option.map_eq_some_iff] at h
  obtain ⟨⟨q', cert⟩, hB, rfl⟩ := h
  unfold Bcert at hB
  split at hB
  · simp at hB
  · rename_i p chain hc
    split at hB
    · simp at hB
    · rename_i k a hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      obtain ⟨rfl, -⟩ := hB
      have hp : p.Prime := climb_prime seed_prime hc
      have hp0 : 0 < p := hp.pos
      unfold landing at hl
      obtain ⟨hk1, hk2, hchk⟩ := scan_some hl
      refine ⟨prime_of_linkCheck hp hchk, ?_, ?_⟩
      · -- `k ≥ ⌈2^(n-2) / p⌉`, quindi `k p ≥ 2^(n-2)`
        have hA : 2 ^ (n - 2) ≤ k * p := by
          by_contra hlt
          have h1 : k * p + p ≤ 2 ^ (n - 2) + p - 1 := by omega
          have h2 : k + 1 ≤ (2 ^ (n - 2) + p - 1) / p := by
            rw [Nat.le_div_iff_mul_le hp0]
            linarith
          omega
        have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          rw [← pow_succ']
          congr 1
          omega
        show 2 ^ (n - 1) ≤ 2 * k * p + 1
        rw [hpow]
        nlinarith
      · -- `k ≤ ⌊(2^(n-1) - 1) / p⌋`, quindi `2 k p + 1 ≤ 2^n - 1`
        have hk3 : k ≤ (2 ^ (n - 1) - 1) / p := by
          have := Nat.min_le_left ((2 ^ (n - 1) - 1) / p)
            ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2)
          omega
        have hkp : k * p ≤ 2 ^ (n - 1) - 1 := (Nat.le_div_iff_mul_le hp0).1 hk3
        have hpos : 0 < 2 ^ (n - 1) := by positivity
        have hkp' : k * p + 1 ≤ 2 ^ (n - 1) := by omega
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        show 2 * k * p + 1 < 2 ^ n
        rw [hpow]
        nlinarith

end ExactPrimes
