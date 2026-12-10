module

public import ExactPrimes.Pocklington
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.NormNum.Prime

/-!
# Certificati di catena e primo seme `p₀`

Un *anello* di catena porta da un primo `p` al primo `N = 2kp + 1` con una base `a`.
`cert22` è il test (2.2) del paper; `linkCheck` aggiunge le condizioni `k ≥ 1` e `2k < p`
(eseguiti dal kernel di Lean, senza `native_decide`); `prime_of_linkCheck` dimostra che un
controllo riuscito implica la primalità.

La catena del seme è quella del §3.1 del paper (OEIS A059411):
`5 → 11 → 23 → 47 → 283 → … → 227290878674737`, tutta certificata con la base 2.
-/

@[expose] public section

namespace ExactPrimes

open Mathlib.Tactic.Primality (powMod powMod_def)

/-- Il test (2.2) del paper sul candidato `N = 2kp + 1` con base `a`:
`a^(N-1) ≡ 1 (mod N)` e `gcd(a^(2k) - 1, N) = 1`. È ciò che l'algoritmo chiama "certificare". -/
def cert22 (p k a : ℕ) : Bool :=
  (powMod a (2 * k * p) (2 * k * p + 1) == 1) &&
    (Nat.gcd (powMod a (2 * k) (2 * k * p + 1) - 1) (2 * k * p + 1) == 1)

/-- Controllo completo di un anello `p ↦ 2kp + 1` con base `a`: `k ≥ 1`, `2k < p` e test (2.2).
È ciò che fa il verificatore del certificato. -/
def linkCheck (p k a : ℕ) : Bool :=
  decide (0 < k) && decide (2 * k < p) && cert22 p k a

theorem linkCheck_iff {p k a : ℕ} :
    linkCheck p k a = true ↔ 0 < k ∧ 2 * k < p ∧ cert22 p k a = true := by
  simp [linkCheck, and_assoc]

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

/-- Punto d'arrivo di una catena di anelli `(k, a)` che parte da `p`. -/
def chainEnd : ℕ → List (ℕ × ℕ) → ℕ
  | p, [] => p
  | p, (k, _) :: l => chainEnd (2 * k * p + 1) l

/-- Controllo di tutta una catena. -/
def chainCheck : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | p, (k, a) :: l => linkCheck p k a && chainCheck (2 * k * p + 1) l

theorem prime_chainEnd {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (h : chainCheck p l = true) : (chainEnd p l).Prime := by
  induction l generalizing p with
  | nil => simpa [chainEnd] using hp
  | cons x l ih =>
    obtain ⟨k, a⟩ := x
    simp only [chainCheck, Bool.and_eq_true] at h
    exact ih (prime_of_linkCheck hp h.1) h.2

/-- Il primo seme `p₀` del paper (48 bit). -/
def seed : ℕ := 227290878674737

/-- La catena `5 → … → p₀`: moltiplicatori `1,1,1,3,3,6,6,15,14,1,6,30,8,24`, base 2. -/
def seedChain : List (ℕ × ℕ) :=
  [(1, 2), (1, 2), (1, 2), (3, 2), (3, 2), (6, 2), (6, 2), (15, 2), (14, 2), (1, 2), (6, 2),
    (30, 2), (8, 2), (24, 2)]

theorem seedChain_end : chainEnd 5 seedChain = seed := by decide +kernel

theorem seedChain_check : chainCheck 5 seedChain = true := by decide +kernel

/-- **§3.1.** Il seme è primo, con il certificato di catena del paper. -/
theorem seed_prime : seed.Prime := by
  have h := prime_chainEnd (by norm_num : Nat.Prime 5) seedChain_check
  rwa [seedChain_end] at h

/-- Il seme ha esattamente 48 bit. -/
theorem seed_size : Nat.size seed = 48 := by
  have h1 : seed < 2 ^ 48 := by decide +kernel
  have h2 : 2 ^ 47 ≤ seed := by decide +kernel
  exact le_antisymm (Nat.size_le.2 h1) (Nat.lt_size.2 h2)

end ExactPrimes
