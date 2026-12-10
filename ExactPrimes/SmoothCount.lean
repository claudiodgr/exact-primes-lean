module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 1 del paper: minorazione "del simplesso" per i numeri lisci

`Psi Y b` è `Ψ(Y, b)`: quanti interi in `[1, Y]` hanno tutti i fattori primi `≤ b`.

Risultati principali:

* `simplex_bound_finset`: per un insieme finito `s` di primi e `X ≥ 1` reale, gli interi in
  `[1, X]` con tutti i fattori primi in `s` sono almeno `(ln X)^t / (t! ∏_{r ∈ s} ln r)`,
  `t = #s`;
* `simplex_bound`: il Lemma 1 nella forma `Ψ(⌊X⌋, b) ≥ (ln X)^t / (t! ∏ ln rᵢ)`.

La dimostrazione è tutta algebrica (nessun integrale): induzione sull'insieme dei primi, più la
disuguaglianza di somma `L^(t+1) ≤ (t+1) c ∑_{j=0}^{⌊L/c⌋} (L - jc)^t` (`pow_succ_le_sum`), che
sostituisce il confronto "cubi unitari / volume del simplesso" del paper.
-/

@[expose] public section

namespace ExactPrimes

open Finset

/-- `Ψ(Y, b)`: numero di interi `b`-lisci in `[1, Y]`. -/
abbrev Psi (Y b : ℕ) : ℕ := (Nat.smoothNumbersUpTo Y (b + 1)).card

/-- Numero di interi in `[1, Y]` con tutti i fattori primi nell'insieme `s`. -/
def cnt (s : Finset ℕ) (Y : ℕ) : ℕ := #{n ∈ range (Y + 1) | n ∈ Nat.factoredNumbers s}

/-- Se tutti gli elementi di `s` sono `≤ b`, i numeri `s`-fattorizzati sono `b`-lisci. -/
theorem cnt_le_Psi {s : Finset ℕ} {b : ℕ} (hs : ∀ r ∈ s, r ≤ b) (Y : ℕ) : cnt s Y ≤ Psi Y b := by
  refine card_le_card fun n hn => ?_
  rw [mem_filter, mem_range] at hn
  obtain ⟨hnY, hnf⟩ := hn
  rw [Nat.mem_factoredNumbers] at hnf
  rw [Nat.mem_smoothNumbersUpTo]
  refine ⟨by omega, Nat.mem_smoothNumbers.2 ⟨hnf.1, fun p hp => ?_⟩⟩
  have := hs p (hnf.2 p hp)
  omega

/-- Passando da `Y` a `Y + 1` il conteggio cresce al più di uno. -/
theorem Psi_succ_le (Y b : ℕ) : Psi (Y + 1) b ≤ Psi Y b + 1 := by
  have hsub : Nat.smoothNumbersUpTo (Y + 1) (b + 1) ⊆
      insert (Y + 1) (Nat.smoothNumbersUpTo Y (b + 1)) := by
    intro n hn
    rw [Nat.mem_smoothNumbersUpTo] at hn
    rw [mem_insert, Nat.mem_smoothNumbersUpTo]
    by_cases h : n = Y + 1
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hn.2⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- `a^(n+1) - b^(n+1) ≤ (n+1) a^n (a - b)` per `0 ≤ b ≤ a`. -/
theorem pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * a ^ n * (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 : 0 ≤ a - b := sub_nonneg.2 hab
    have e0 : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    have e1 : a * (a ^ (n + 1) - b ^ (n + 1)) ≤ a * ((n + 1) * a ^ n * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have e2 : b ^ (n + 1) * (a - b) ≤ a ^ (n + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right h1 h2
    have e3 : a * ((n + 1) * a ^ n * (a - b)) + a ^ (n + 1) * (a - b) =
        ((n + 1 : ℕ) + 1 : ℝ) * a ^ (n + 1) * (a - b) := by
      push_cast
      ring
    rw [e0, ← e3]
    linarith

/-- Disuguaglianza di somma: `L^(t+1) ≤ (t+1) c ∑_{j=0}^{n} (L - jc)^t` con `n = ⌊L/c⌋`.
È la versione discreta di `∫₀^{L/c} (L - xc)^t dx = L^(t+1) / ((t+1) c)`. -/
theorem pow_succ_le_sum (t : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ) (L : ℝ), 0 ≤ L → ⌊L / c⌋₊ = n →
      L ^ (t + 1) ≤ (t + 1) * c * ∑ j ∈ range (n + 1), (L - j * c) ^ t := by
  intro n
  induction n with
  | zero =>
    intro L hL hfl
    have hlt : L / c < 1 := by
      have := Nat.lt_floor_add_one (L / c)
      rw [hfl] at this
      simpa using this
    have hLc : L < c := by rwa [div_lt_one hc] at hlt
    have hLt : 0 ≤ L ^ t := pow_nonneg hL t
    have h1 : L * L ^ t ≤ c * L ^ t := mul_le_mul_of_nonneg_right hLc.le hLt
    have h2 : 0 ≤ (t : ℝ) * (c * L ^ t) :=
      mul_nonneg (Nat.cast_nonneg t) (mul_nonneg hc.le hLt)
    have e : L ^ (t + 1) = L * L ^ t := by ring
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    rw [e]
    nlinarith
  | succ n ih =>
    intro L hL hfl
    have hge : ((n + 1 : ℕ) : ℝ) ≤ L / c := by
      rw [← hfl]
      exact Nat.floor_le (div_nonneg hL hc.le)
    have hone : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hcL : c ≤ L := by
      have h1 : (1 : ℝ) ≤ L / c := hone.trans hge
      rwa [le_div_iff₀ hc, one_mul] at h1
    have hL' : 0 ≤ L - c := sub_nonneg.2 hcL
    have hfl' : ⌊(L - c) / c⌋₊ = n := by
      have e : (L - c) / c = L / c - 1 := by
        field_simp
      rw [e, Nat.floor_sub_one, hfl]
      rfl
    have IH := ih (L - c) hL' hfl'
    have hsum : ∑ j ∈ range (n + 1), (L - ((j + 1 : ℕ) : ℝ) * c) ^ t =
        ∑ j ∈ range (n + 1), (L - c - (j : ℝ) * c) ^ t := by
      refine sum_congr rfl fun j _ => ?_
      congr 1
      push_cast
      ring
    have hA := pow_succ_sub_pow_succ_le hL' (sub_le_self L hc.le) t
    have e : L - (L - c) = c := by ring
    rw [e] at hA
    rw [sum_range_succ', hsum]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have e2 : ((t : ℝ) + 1) * c * (∑ j ∈ range (n + 1), (L - c - (j : ℝ) * c) ^ t + L ^ t) =
        ((t : ℝ) + 1) * c * ∑ j ∈ range (n + 1), (L - c - (j : ℝ) * c) ^ t +
          ((t : ℝ) + 1) * L ^ t * c := by ring
    rw [e2]
    linarith

/-- **Minorazione del simplesso per un insieme finito di primi.** -/
theorem simplex_bound_finset (s : Finset ℕ) :
    (∀ r ∈ s, r.Prime) → ∀ X : ℝ, 1 ≤ X →
      Real.log X ^ #s / ((#s).factorial * ∏ r ∈ s, Real.log (r : ℝ)) ≤ (cnt s ⌊X⌋₊ : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ X hX
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.2 hX
    have hc : cnt ∅ ⌊X⌋₊ = 1 := by
      unfold cnt
      have : {n ∈ range (⌊X⌋₊ + 1) | n ∈ Nat.factoredNumbers ∅} = {1} := by
        ext n
        simp only [mem_filter, mem_range, Nat.factoredNumbers_empty, Set.mem_singleton_iff,
          mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩
          rfl
        · rintro rfl
          exact ⟨by omega, rfl⟩
      rw [this, card_singleton]
    rw [hc]
    simp
  | insert r s hr ih =>
    intro hs X hX
    have hrp : r.Prime := hs r (mem_insert_self r s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have IH := ih hs'
    have hr1 : (1 : ℝ) < r := by exact_mod_cast hrp.one_lt
    have hr0 : (0 : ℝ) < r := by linarith
    have hcpos : 0 < Real.log (r : ℝ) := Real.log_pos hr1
    have hLnn : 0 ≤ Real.log X := Real.log_nonneg hX
    have hX0 : 0 < X := by linarith
    have hPpos : 0 < ∏ q ∈ s, Real.log (q : ℝ) :=
      Finset.prod_pos fun q hq => Real.log_pos (by exact_mod_cast (hs' q hq).one_lt)
    -- per `j ≤ ⌊ln X / ln r⌋` si ha `r^j ≤ X`
    have hpow : ∀ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1), (r : ℝ) ^ j ≤ X := by
      intro j hj
      have hjJ : j ≤ ⌊Real.log X / Real.log (r : ℝ)⌋₊ := by
        rw [mem_range] at hj
        omega
      have h1 : (j : ℝ) ≤ Real.log X / Real.log (r : ℝ) :=
        (Nat.cast_le.2 hjJ).trans (Nat.floor_le (div_nonneg hLnn hcpos.le))
      have h2 : (j : ℝ) * Real.log (r : ℝ) ≤ Real.log X := (le_div_iff₀ hcpos).1 h1
      rw [← Real.log_le_log_iff (pow_pos hr0 j) hX0, Real.log_pow]
      exact h2
    -- passo combinatorio: le copie `r^j · (numeri s-fattorizzati ≤ X / r^j)` sono disgiunte
    have hcard : ∑ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
        cnt s ⌊X / (r : ℝ) ^ j⌋₊ ≤ cnt (insert r s) ⌊X⌋₊ := by
      unfold cnt
      rw [← Finset.card_sigma]
      refine card_le_card_of_injOn (fun x : (_ : ℕ) × ℕ => r ^ x.1 * x.2) ?_ ?_
      · rintro ⟨j, y⟩ hjy
        simp only [mem_coe, mem_sigma, mem_filter, mem_range] at hjy
        rw [mem_coe, mem_filter, mem_range]
        obtain ⟨-, hy, hyf⟩ := hjy
        refine ⟨?_, Nat.pow_mul_mem_factoredNumbers hrp j hyf⟩
        have hrj : (0 : ℝ) < (r : ℝ) ^ j := pow_pos hr0 j
        have hy1 : (y : ℝ) ≤ X / (r : ℝ) ^ j := by
          have h1 : y ≤ ⌊X / (r : ℝ) ^ j⌋₊ := by omega
          exact (Nat.cast_le.2 h1).trans (Nat.floor_le (div_nonneg hX0.le hrj.le))
        have hy2 : (y : ℝ) * (r : ℝ) ^ j ≤ X := (le_div_iff₀ hrj).1 hy1
        have hle : r ^ j * y ≤ ⌊X⌋₊ := by
          apply Nat.le_floor
          push_cast
          linarith
        show r ^ j * y < ⌊X⌋₊ + 1
        omega
      · rintro ⟨j, y⟩ hjy ⟨j', y'⟩ hjy' heq
        simp only [mem_coe, mem_sigma, mem_filter] at hjy hjy'
        have hyf := hjy.2.2
        have hyf' := hjy'.2.2
        have hinj := (Nat.equivProdNatFactoredNumbers hrp hr).injective
        have h := @hinj (j, ⟨y, hyf⟩) (j', ⟨y', hyf'⟩) (Subtype.ext heq)
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h
        have h3 : y = y' := congrArg Subtype.val h2
        subst h3
        rfl
    -- ipotesi induttiva su ciascuna copia
    have hterm : ∀ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
        (Real.log X - j * Real.log (r : ℝ)) ^ #s / ((#s).factorial * ∏ q ∈ s, Real.log (q : ℝ)) ≤
          (cnt s ⌊X / (r : ℝ) ^ j⌋₊ : ℝ) := by
      intro j hj
      have hrj : (0 : ℝ) < (r : ℝ) ^ j := pow_pos hr0 j
      have h1 : 1 ≤ X / (r : ℝ) ^ j := (one_le_div hrj).2 (hpow j hj)
      have h := IH (X / (r : ℝ) ^ j) h1
      rw [Real.log_div hX0.ne' hrj.ne', Real.log_pow] at h
      exact h
    have hsum := pow_succ_le_sum (#s) hcpos _ (Real.log X) hLnn rfl
    have hK : 0 < ((#s).factorial : ℝ) * ∏ q ∈ s, Real.log (q : ℝ) :=
      mul_pos (by exact_mod_cast Nat.factorial_pos _) hPpos
    have hstep : Real.log X ^ (#s + 1) /
        (((#s + 1).factorial : ℝ) * (Real.log (r : ℝ) * ∏ q ∈ s, Real.log (q : ℝ))) =
        Real.log X ^ (#s + 1) / (((#s : ℝ) + 1) * Real.log (r : ℝ)) /
          (((#s).factorial : ℝ) * ∏ q ∈ s, Real.log (q : ℝ)) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hle : Real.log X ^ (#s + 1) / (((#s : ℝ) + 1) * Real.log (r : ℝ)) ≤
        ∑ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
          (Real.log X - j * Real.log (r : ℝ)) ^ #s := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc Real.log X ^ #(insert r s) /
          ((#(insert r s)).factorial * ∏ q ∈ insert r s, Real.log (q : ℝ))
        = Real.log X ^ (#s + 1) / (((#s : ℝ) + 1) * Real.log (r : ℝ)) /
            (((#s).factorial : ℝ) * ∏ q ∈ s, Real.log (q : ℝ)) := by
          rw [card_insert_of_notMem hr, prod_insert hr, hstep]
      _ ≤ (∑ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
            (Real.log X - j * Real.log (r : ℝ)) ^ #s) /
            (((#s).factorial : ℝ) * ∏ q ∈ s, Real.log (q : ℝ)) :=
          div_le_div_of_nonneg_right hle hK.le
      _ = ∑ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
            (Real.log X - j * Real.log (r : ℝ)) ^ #s /
              (((#s).factorial : ℝ) * ∏ q ∈ s, Real.log (q : ℝ)) := by
          rw [Finset.sum_div]
      _ ≤ ∑ j ∈ range (⌊Real.log X / Real.log (r : ℝ)⌋₊ + 1),
            (cnt s ⌊X / (r : ℝ) ^ j⌋₊ : ℝ) := Finset.sum_le_sum hterm
      _ ≤ (cnt (insert r s) ⌊X⌋₊ : ℝ) := by exact_mod_cast hcard

/-- **Lemma 1** (Konyagin–Pomerance, Lemma 2.2). Se `r₁ < … < r_t` sono i primi `≤ b` e
`X ≥ 1` è reale, allora `Ψ(⌊X⌋, b) ≥ (ln X)^t / (t! · ∏ ln rᵢ)`. -/
theorem simplex_bound (b : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi ⌊X⌋₊ b : ℝ) := by
  have h := simplex_bound_finset (Nat.primesBelow (b + 1))
    (fun r hr => (Nat.mem_primesBelow.1 hr).2) X hX
  refine h.trans ?_
  exact_mod_cast cnt_le_Psi (fun r hr => by have := (Nat.mem_primesBelow.1 hr).1; omega) _

/-- Passaggio al limite da sinistra: se `f` è continua in `X` e `f x ≤ c` per `a < x < X`,
allora `f X ≤ c`. -/
theorem le_of_forall_Ioo_le {f : ℝ → ℝ} {a X c : ℝ} (ha : a < X) (hf : ContinuousAt f X)
    (h : ∀ x ∈ Set.Ioo a X, f x ≤ c) : f X ≤ c := by
  have hev : ∀ᶠ x in nhdsWithin X (Set.Iio X), f x ≤ c := by
    filter_upwards [Ioo_mem_nhdsLT ha] with x hx using h x hx
  exact le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto) hev

/-- **Lemma 1 nella forma esatta del paper** (equazione (2.1)): per ogni reale `X > 1`,
`Ψ(⌈X⌉ - 1, b) ≥ (ln X)^t / (t! · ∏ ln rᵢ)`. Qui `Ψ(⌈X⌉ - 1, b)` conta gli interi lisci
*strettamente minori* di `X`. Si ottiene da `simplex_bound` per continuità da sinistra. -/
theorem simplex_bound_lt (b : ℕ) (X : ℝ) (hX : 1 < X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi (⌈X⌉₊ - 1) b : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hceil2 : 2 ≤ ⌈X⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hX)
  have e : ((⌈X⌉₊ - 1 : ℕ) : ℝ) = (⌈X⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hYlt : ((⌈X⌉₊ - 1 : ℕ) : ℝ) < X := by
    have := Nat.ceil_lt_add_one hX0.le
    rw [e]
    linarith
  have hXle : X ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    have := Nat.le_ceil X
    rw [e]
    linarith
  have hY1 : (1 : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ ⌈X⌉₊ - 1)
  refine le_of_forall_Ioo_le (f := fun x => Real.log x ^ (Nat.primesBelow (b + 1)).card /
      ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r))
    hYlt ?_ ?_
  · exact ((Real.continuousAt_log hX0.ne').pow _).div_const _
  · intro x hx
    have hx1 : 1 ≤ x := hY1.trans hx.1.le
    have hfl : ⌊x⌋₊ = ⌈X⌉₊ - 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨hx.1.le, by linarith [hx.2]⟩
    have h := simplex_bound b x hx1
    rw [hfl] at h
    exact h

/-- Descrizione di `Ψ` con le parole del paper: `m` è contato da `Ψ(Y, b)` se e solo se
`1 ≤ m ≤ Y` e ogni fattore primo di `m` è `≤ b`. -/
theorem mem_smoothNumbersUpTo_iff {Y b m : ℕ} :
    m ∈ Nat.smoothNumbersUpTo Y (b + 1) ↔ 1 ≤ m ∧ m ≤ Y ∧ ∀ r, r.Prime → r ∣ m → r ≤ b := by
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers]
  constructor
  · rintro ⟨hY, h0, hall⟩
    refine ⟨Nat.pos_of_ne_zero h0, hY, fun r hr hdvd => ?_⟩
    have := hall r ((Nat.mem_primeFactorsList h0).2 ⟨hr, hdvd⟩)
    omega
  · rintro ⟨h1, hY, hall⟩
    refine ⟨hY, by omega, fun r hr => ?_⟩
    have := hall r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)
    omega

end ExactPrimes
