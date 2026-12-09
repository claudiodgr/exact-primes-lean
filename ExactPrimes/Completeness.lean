import Mathlib
import ExactPrimes.Soundness
import ExactPrimes.Hypothesis
import ExactPrimes.Thresholds

/-!
# Teorema 1, terminazione: sotto `H_seed` l'algoritmo `B(n)` non fallisce mai

Il file segue i passi 1–4 della dimostrazione del paper.

* Strumenti: `linkCheck_of_witness` (un testimone di Pocklington supera il controllo booleano),
  `scan_isSome` (se un moltiplicatore certificabile sta nell'intervallo, la scansione trova
  qualcosa), `Psi_mono`, e due lemmi sui logaritmi in base 2.
* Passo 1 (disuguaglianze di soglia): `le_D_mul_L`, `mul_D_lt_of_lt_L`, `D_sq_mul_le`,
  `four_D_lt_L`, `two_pow_56_mul_le`.
* Passo 2 (un gradino della salita): `exists_link_B3`.
* Passo 3 (tutta la salita e finestra di atterraggio): `climb_complete`.
* Passo 4 (atterraggio esatto): `landing_complete`.
* Conclusione: `B_complete`.

Rispetto al paper cambia un solo dettaglio tecnico: per verificare `2^(n-1) ≤ U(p)` qui si usa
la stima `log₂ p ≥ n/2 + 20` (da `D² · 2^44 ≤ 2^n`) invece di `log₂ p > 3n/4 - 2`. È più debole
ma basta, e si dimostra con una semplice induzione su `n`.
-/

namespace ExactPrimes

open Mathlib.Tactic.Primality (powMod powMod_def)

/-! ### Strumenti -/

/-- Un testimone di Pocklington supera il controllo booleano `linkCheck`
(inverso di `prime_of_linkCheck`). -/
theorem linkCheck_of_witness {p k a : ℕ} (hk : 0 < k) (hkp : 2 * k < p)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) : linkCheck p k a = true := by
  have hp0 : 0 < p := by omega
  have hpos : 0 < 2 * k * p := by positivity
  have hN1 : 1 < 2 * k * p + 1 := by omega
  have e1 : a ^ (2 * k * p) % (2 * k * p + 1) = 1 := by
    have h := h1
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hN1] at h
  have hr : 1 ≤ a ^ (2 * k) % (2 * k * p + 1) := by
    by_contra hlt
    have h0 : a ^ (2 * k) % (2 * k * p + 1) = 0 := by omega
    have h3 : a ^ (2 * k * p) % (2 * k * p + 1) = 0 := by
      rw [pow_mul, Nat.pow_mod, h0, zero_pow hp0.ne', Nat.zero_mod]
    omega
  have hsplit : a ^ (2 * k) - 1 = (2 * k * p + 1) * (a ^ (2 * k) / (2 * k * p + 1)) +
      (a ^ (2 * k) % (2 * k * p + 1) - 1) := by
    have := Nat.div_add_mod (a ^ (2 * k)) (2 * k * p + 1)
    omega
  have hmod : (a ^ (2 * k) - 1) % (2 * k * p + 1) =
      (a ^ (2 * k) % (2 * k * p + 1) - 1) % (2 * k * p + 1) := by
    rw [hsplit, Nat.mul_add_mod]
  have e2 : Nat.gcd (a ^ (2 * k) % (2 * k * p + 1) - 1) (2 * k * p + 1) = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, ← hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h2
  simp only [linkCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, powMod_def]
  exact ⟨⟨⟨hk, hkp⟩, e1⟩, e2⟩

/-- I primi `≤ 5` sono esattamente le tre basi della salita. -/
theorem mem_B3 {a : ℕ} (ha : a.Prime) (h : a ≤ 5) : a ∈ B3 := by
  have h2 := ha.two_le
  interval_cases a <;> first | decide | exact absurd ha (by norm_num)

/-- I primi `≤ 23` sono esattamente le nove basi dell'atterraggio. -/
theorem mem_B9 {a : ℕ} (ha : a.Prime) (h : a ≤ 23) : a ∈ B9 := by
  have h2 := ha.two_le
  interval_cases a <;> first | decide | exact absurd ha (by norm_num)

/-- Se nell'intervallo scandito c'è un moltiplicatore certificabile, la scansione ha successo. -/
theorem scan_isSome {bases : List ℕ} {p : ℕ} : ∀ {c lo k a : ℕ}, lo ≤ k → k < lo + c →
    a ∈ bases → linkCheck p k a = true → (scan bases p lo c).isSome = true
  | 0, lo, k, a, h1, h2, _, _ => by omega
  | c + 1, lo, k, a, h1, h2, ha, hc => by
    rw [scan]
    split
    · rfl
    · rename_i hfb
      have hne : k ≠ lo := by
        rintro rfl
        unfold findBase at hfb
        have := List.find?_eq_none.1 hfb a ha
        simp [hc] at this
      exact scan_isSome (by omega) (by omega) ha hc

/-- `Ψ(Y, b)` è crescente in `Y`. -/
theorem Psi_mono {Y Y' : ℕ} (h : Y ≤ Y') (b : ℕ) : Psi Y b ≤ Psi Y' b := by
  refine Finset.card_le_card fun n hn => ?_
  rw [Nat.mem_smoothNumbersUpTo] at hn ⊢
  exact ⟨hn.1.trans h, hn.2⟩

/-- `p < 2^m` implica `log₂ p < m`. -/
theorem logb_two_lt_of_lt_two_pow {p m : ℕ} (hp : 0 < p) (h : p < 2 ^ m) :
    Real.logb 2 p < m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : (p : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_lt_log hp' h'
  rw [Real.log_pow] at hlog
  rw [← Real.log_div_log, div_lt_iff₀ hlog2]
  exact hlog

/-- `2^e ≤ p^j` implica `e ≤ j · log₂ p`. -/
theorem le_mul_logb_two {p e j : ℕ} (hp : 0 < p) (h : 2 ^ e ≤ p ^ j) :
    (e : ℝ) ≤ j * Real.logb 2 p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : (2 : ℝ) ^ e ≤ (p : ℝ) ^ j := by exact_mod_cast h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [← Real.log_div_log, mul_div_assoc', le_div_iff₀ hlog2]
  exact hlog

/-! ### Passo 1: disuguaglianze di soglia -/

theorem D_pos {n : ℕ} (hn : 1 ≤ n) : 0 < D n := by
  have : 0 < n := hn
  unfold D
  positivity

/-- `L = ⌈2^(n-2) / D⌉` soddisfa `2^(n-2) ≤ D · L`. -/
theorem le_D_mul_L {n : ℕ} (hn : 1 ≤ n) : 2 ^ (n - 2) ≤ D n * L n := by
  have hD := D_pos hn
  unfold L
  have hdm := Nat.div_add_mod (2 ^ (n - 2) + D n - 1) (D n)
  have hlt := Nat.mod_lt (2 ^ (n - 2) + D n - 1) hD
  omega

/-- Se `p < L` allora `p · D < 2^(n-2)`. -/
theorem mul_D_lt_of_lt_L {n p : ℕ} (hn : 1 ≤ n) (h : p < L n) : p * D n < 2 ^ (n - 2) := by
  have hD := D_pos hn
  have h1 : D n * (p + 1) ≤ D n * L n := Nat.mul_le_mul_left _ h
  have h2 : D n * L n ≤ 2 ^ (n - 2) + D n - 1 := by
    unfold L
    exact Nat.mul_div_le _ _
  have hA : 0 < 2 ^ (n - 2) := by positivity
  have e : D n * (p + 1) = p * D n + D n := by ring
  omega

/-- `D² · 2^44 ≤ 2^n` per `n ≥ 127`: in particolare `D` è molto più piccolo di `2^(n/2)`. -/
theorem D_sq_mul_le {n : ℕ} (hn : 127 ≤ n) : D n ^ 2 * 2 ^ 44 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [D]
  | succ n hn ih =>
    have hnn : 127 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h1 : 8 * (n + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
    have h2 : 8 * ((n + 1) ^ 2 + 1) ≤ 9 * (n ^ 2 + 1) := by nlinarith
    have h3 : 64 * D (n + 1) ≤ 81 * D n := by
      have h12 := Nat.mul_le_mul h1 h2
      unfold D
      calc 64 * (2 * (n + 1) ^ 2 * ((n + 1) ^ 2 + 1))
          = 2 * (8 * (n + 1) ^ 2 * (8 * ((n + 1) ^ 2 + 1))) := by ring
        _ ≤ 2 * (9 * n ^ 2 * (9 * (n ^ 2 + 1))) := Nat.mul_le_mul_left _ h12
        _ = 81 * (2 * n ^ 2 * (n ^ 2 + 1)) := by ring
    have h4 : (64 * D (n + 1)) ^ 2 ≤ (81 * D n) ^ 2 := Nat.pow_le_pow_left h3 2
    have h5 : D (n + 1) ^ 2 * 2 ^ 44 * 4096 ≤ 2 ^ (n + 1) * 4096 := by
      calc D (n + 1) ^ 2 * 2 ^ 44 * 4096 = (64 * D (n + 1)) ^ 2 * 2 ^ 44 := by ring
        _ ≤ (81 * D n) ^ 2 * 2 ^ 44 := Nat.mul_le_mul_right _ h4
        _ = 6561 * (D n ^ 2 * 2 ^ 44) := by ring
        _ ≤ 6561 * 2 ^ n := Nat.mul_le_mul_left _ ih
        _ ≤ 8192 * 2 ^ n := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (n + 1) * 4096 := by ring
    exact Nat.le_of_mul_le_mul_right h5 (by norm_num)

/-- `4D < L` per `n ≥ 127` (parte di (4.1) nel paper). -/
theorem four_D_lt_L {n : ℕ} (hn : 127 ≤ n) : 4 * D n < L n := by
  by_contra hle
  have hle' : L n ≤ 4 * D n := by omega
  have h1 : D n * L n ≤ D n * (4 * D n) := Nat.mul_le_mul_left _ hle'
  have h2 := le_D_mul_L (n := n) (by omega)
  have h3 := D_sq_mul_le hn
  have e : D n * (4 * D n) = 4 * D n ^ 2 := by ring
  have hpown : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hn2 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn2]
    rw [pow_add]
    ring
  have hD2 : 0 < D n ^ 2 := by
    have := D_pos (n := n) (by omega)
    positivity
  omega

/-- `2^56 (n² + 1) ≤ 2^(n-2)` per `n ≥ 127`: serve a far partire la salita dal seme. -/
theorem two_pow_56_mul_le {n : ℕ} (hn : 127 ≤ n) : 2 ^ 56 * (n ^ 2 + 1) ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : (n + 1) ^ 2 + 1 ≤ 2 * (n ^ 2 + 1) := by nlinarith
    rw [e]
    calc 2 ^ 56 * ((n + 1) ^ 2 + 1) ≤ 2 ^ 56 * (2 * (n ^ 2 + 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 56 * (n ^ 2 + 1)) := by ring
      _ ≤ 2 * 2 ^ (n - 2) := Nat.mul_le_mul_left _ ih

/-! ### Passo 2: un gradino della salita -/

/-- **Passo 2.** Sotto `H_seed`, per ogni primo `p ≥ p₀` esiste un moltiplicatore
`1 ≤ k ≤ (bit p)²` che una delle tre basi `{2, 3, 5}` certifica. -/
theorem exists_link_B3 (h : HSeed) {p : ℕ} (hp : p.Prime) (hseed : seed ≤ p) :
    ∃ k a, 1 ≤ k ∧ k ≤ Nat.size p ^ 2 ∧ a ∈ B3 ∧ linkCheck p k a = true := by
  have hp0 : 0 < p := hp.pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hm48 : 48 ≤ Nat.size p := by
    rw [← seed_size]
    exact Nat.size_le_size hseed
  have hplt : p < 2 ^ Nat.size p := Nat.lt_size_self p
  have hpge : 2 ^ (Nat.size p - 1) ≤ p := Nat.lt_size.1 (by omega)
  have hpow : 2 ^ Nat.size p = 2 * 2 ^ (Nat.size p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  -- `47 ≤ log₂ p < bit p`
  have hℓlt : Real.logb 2 p < (Nat.size p : ℝ) := logb_two_lt_of_lt_two_pow hp0 hplt
  have hℓge : (47 : ℝ) ≤ Real.logb 2 p := by
    have h47 : 2 ^ 47 ≤ p ^ 1 := by
      rw [pow_one]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpge
    have := le_mul_logb_two hp0 h47
    push_cast at this
    linarith
  have hℓ0 : (0 : ℝ) ≤ Real.logb 2 p := by linarith
  -- `H_seed` in `X = 2p`
  have hU : 2 * (p : ℝ) ≤ U p := by
    unfold U
    have h5 : (47 : ℝ) ^ 5 ≤ Real.logb 2 p ^ 5 := pow_le_pow_left₀ (by norm_num) hℓge 5
    have h2 : (2 : ℝ) ≤ Real.logb 2 p ^ 5 := by
      have : (2 : ℝ) ≤ 47 ^ 5 := by norm_num
      linarith
    nlinarith
  obtain ⟨q, hq, hmod, hlo, hhi⟩ := h p hp hseed (2 * p) le_rfl hU
  -- `q = 2pk + 1`
  have h2p1 : 1 < 2 * p := by omega
  have hqmod : q % (2 * p) = 1 := by
    have hm := hmod
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt h2p1] at hm
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * p * k + 1 := ⟨q / (2 * p), by
    have := Nat.div_add_mod q (2 * p)
    omega⟩
  have e : 2 * k * p + 1 = 2 * p * k + 1 := by ring
  have hN : (2 * k * p + 1).Prime := by
    rw [e]
    exact hq
  have hlo' : 2 * p < 2 * p * k + 1 := by exact_mod_cast hlo
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · exact hk
  -- `k ≤ (bit p)²`
  have hk2 : k ≤ Nat.size p ^ 2 := by
    by_contra hcon
    have hcon' : Nat.size p ^ 2 + 1 ≤ k := by omega
    have hc : (Nat.size p : ℝ) ^ 2 + 1 ≤ (k : ℝ) := by exact_mod_cast hcon'
    have hsq : Real.logb 2 p ^ 2 < (Nat.size p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hℓlt hℓ0 (by norm_num)
    have a1 : 2 * (p : ℝ) * ((Nat.size p : ℝ) ^ 2 + 1) ≤ 2 * (p : ℝ) * k :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have a2 : 2 * (p : ℝ) * Real.logb 2 p ^ 2 < 2 * (p : ℝ) * (Nat.size p : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    have hhi' : 2 * (p : ℝ) * k + 1 ≤ 2 * p + 2 * p * Real.logb 2 p ^ 2 := by
      have hh := hhi
      unfold W at hh
      push_cast at hh
      linarith
    linarith
  -- il test con tre basi è esatto su questo candidato
  have h2k : 2 * k < p := by
    have t := two_mul_sq_lt_two_pow (m := Nat.size p) (by omega)
    omega
  have h2p : 2 * p ≤ 2 * k * p := by nlinarith
  have hΨ : 2 * k < (Nat.smoothNumbersUpTo (2 * k * p) (5 + 1)).card := by
    have t3 := threshold_B3 (m := Nat.size p) (by omega)
    have mono := Psi_mono (Y := 2 ^ Nat.size p - 1) (Y' := 2 * k * p) (by omega) 5
    show 2 * k < Psi (2 * k * p) 5
    omega
  obtain ⟨a, ha, ha5, hw1, hw2⟩ := exists_witness hk1 hN hΨ
  exact ⟨k, a, hk1, hk2, mem_B3 ha ha5, linkCheck_of_witness hk1 h2k hw1 hw2⟩

/-! ### Passo 3: tutta la salita -/

/-- **Passo 3.** Sotto `H_seed` la fase 1 termina su un primo `p_r` con
`L ≤ p_r < 2^(n-2) / (n² + 1)` (la finestra (4.2) del paper). L'invariante è
`p (n² + 1) < 2^(n-2)`; il numero di gradini è limitato perché ogni gradino aggiunge un bit. -/
theorem climb_complete (h : HSeed) {n : ℕ} (hn : 127 ≤ n) :
    ∀ (fuel p : ℕ) (acc : List (ℕ × ℕ × ℕ)), p.Prime → seed ≤ p →
      p * (n ^ 2 + 1) < 2 ^ (n - 2) → n ≤ fuel + Nat.size p →
      ∃ pr chain, climb (L n) fuel p acc = some (pr, chain) ∧ pr.Prime ∧ seed ≤ pr ∧
        L n ≤ pr ∧ pr * (n ^ 2 + 1) < 2 ^ (n - 2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p acc hp hseed hup hfuel
    exfalso
    have hplt : p < 2 ^ (n - 2) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by positivity)) hup
    have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
    omega
  | succ fuel ih =>
    intro p acc hp hseed hup hfuel
    rw [climb]
    by_cases hLp : L n ≤ p
    · exact ⟨p, acc.reverse, by simp [hLp], hp, hseed, hLp, hup⟩
    · have hlt : p < L n := by omega
      have hp0 : 0 < p := hp.pos
      obtain ⟨k, a, hk1, hk2, haB, hchk⟩ := exists_link_B3 h hp hseed
      have hsome := scan_isSome (bases := B3) (p := p) (lo := 1) (c := Nat.size p ^ 2)
        hk1 (by omega) haB hchk
      obtain ⟨⟨k', a'⟩, hs⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨hk'1, hk'2, hchk'⟩ := scan_some hs
      have hs' : scan B3 p 1 (bit p ^ 2) = some (k', a') := hs
      simp only [hLp, ite_false, hs']
      -- dati sul nuovo primo
      have hm48 : 48 ≤ Nat.size p := by
        rw [← seed_size]
        exact Nat.size_le_size hseed
      have hpge : 2 ^ (Nat.size p - 1) ≤ p := Nat.lt_size.1 (by omega)
      have hpow : 2 ^ Nat.size p = 2 * 2 ^ (Nat.size p - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hpD := mul_D_lt_of_lt_L (n := n) (by omega) hlt
      have hD0 := D_pos (n := n) (by omega)
      have hplt : p < 2 ^ (n - 2) := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hD0) hpD
      have hsz : Nat.size p ≤ n - 2 := Nat.size_le.2 hplt
      have h2p : 2 * p ≤ 2 * k' * p := by nlinarith
      apply ih
      · exact prime_of_linkCheck hp hchk'
      · omega
      · -- invariante: `(2k'p + 1)(n² + 1) ≤ 2n² p (n² + 1) = p · D < 2^(n-2)`
        have hsq1 : Nat.size p ^ 2 ≤ (n - 2) ^ 2 := Nat.pow_le_pow_left hsz 2
        have hsq2 : (n - 2) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
        have s0 : k' + 1 ≤ n ^ 2 := by omega
        have s0' : (k' + 1) * p ≤ n ^ 2 * p := Nat.mul_le_mul_right p s0
        have s1 : 2 * k' * p + 1 ≤ 2 * n ^ 2 * p := by nlinarith
        have s2 := Nat.mul_le_mul_right (n ^ 2 + 1) s1
        have s3 : 2 * n ^ 2 * p * (n ^ 2 + 1) = p * D n := by
          unfold D
          ring
        rw [s3] at s2
        exact lt_of_le_of_lt s2 hpD
      · -- ogni gradino aggiunge almeno un bit
        have hbit : Nat.size p < Nat.size (2 * k' * p + 1) := Nat.lt_size.2 (by omega)
        omega

/-! ### Passo 4: atterraggio esatto -/

/-- **Passo 4.** Sotto `H_seed`, da un primo `p` nella finestra (4.2) la fase 2 trova un
moltiplicatore certificato dalle nove basi. -/
theorem landing_complete (h : HSeed) {n : ℕ} (hn : 127 ≤ n) {p : ℕ} (hp : p.Prime)
    (hseed : seed ≤ p) (hL : L n ≤ p) (hup : p * (n ^ 2 + 1) < 2 ^ (n - 2)) :
    (landing n p).isSome = true := by
  have hp0 : 0 < p := hp.pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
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
  have hD0 : 0 < D n := D_pos (by omega)
  have hAD : 2 ^ (n - 2) ≤ D n * p :=
    (le_D_mul_L (n := n) (by omega)).trans (Nat.mul_le_mul_left _ hL)
  have hDsq := D_sq_mul_le hn
  have hpltA : p < 2 ^ (n - 2) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by positivity)) hup
  -- `p² ≥ 2^(n+40)`, cioè `log₂ p ≥ n/2 + 20`
  have hp2 : 2 ^ (n + 40) ≤ p ^ 2 := by
    have h1 : (2 ^ (n - 2)) ^ 2 ≤ (D n * p) ^ 2 := Nat.pow_le_pow_left hAD 2
    have h2 : 2 ^ n * 2 ^ (n + 40) = (2 ^ (n - 2)) ^ 2 * 2 ^ 44 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    have h3 : 2 ^ n * 2 ^ (n + 40) ≤ 2 ^ n * p ^ 2 := by
      calc 2 ^ n * 2 ^ (n + 40) = (2 ^ (n - 2)) ^ 2 * 2 ^ 44 := h2
        _ ≤ (D n * p) ^ 2 * 2 ^ 44 := Nat.mul_le_mul_right _ h1
        _ = D n ^ 2 * 2 ^ 44 * p ^ 2 := by ring
        _ ≤ 2 ^ n * p ^ 2 := Nat.mul_le_mul_right _ hDsq
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have hℓ1 : (n : ℝ) + 40 ≤ 2 * Real.logb 2 p := by
    have := le_mul_logb_two hp0 hp2
    push_cast at this
    exact this
  have hℓn : Real.logb 2 p < n :=
    logb_two_lt_of_lt_two_pow hp0
      (lt_trans hpltA (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hℓm : Real.logb 2 p < (Nat.size p : ℝ) :=
    logb_two_lt_of_lt_two_pow hp0 (Nat.lt_size_self p)
  have hx : (127 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ0 : (0 : ℝ) ≤ Real.logb 2 p := by linarith
  -- `2^(n-1) ≤ U(p)`
  have hU : (2 : ℝ) ^ (n - 1) ≤ U p := by
    unfold U
    have c1 : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ ((2 * (D n * p) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (n - 1) ≤ 2 * (D n * p))
    have c2 : 2 * (D n : ℝ) ≤ Real.logb 2 p ^ 5 := by
      have hD : (D n : ℝ) = 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 1) := by
        unfold D
        push_cast
        ring
      have hhalf : ((n : ℝ) + 40) / 2 ≤ Real.logb 2 p := by linarith
      have h5 : (((n : ℝ) + 40) / 2) ^ 5 ≤ Real.logb 2 p ^ 5 :=
        pow_le_pow_left₀ (by positivity) hhalf 5
      have hn0 : (0 : ℝ) ≤ n := by linarith
      have hpoly : 2 * (2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 1)) ≤ (((n : ℝ) + 40) / 2) ^ 5 := by
        nlinarith [pow_nonneg hn0 5, pow_nonneg hn0 4, pow_nonneg hn0 3, pow_nonneg hn0 2]
      rw [hD]
      linarith
    push_cast at c1
    calc (2 : ℝ) ^ (n - 1) ≤ 2 * ((D n : ℝ) * p) := c1
      _ = 2 * (D n : ℝ) * p := by ring
      _ ≤ Real.logb 2 p ^ 5 * p := mul_le_mul_of_nonneg_right c2 hp'.le
      _ = p * Real.logb 2 p ^ 5 := by ring
  have hX1 : 2 * (p : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have : 2 * p ≤ 2 ^ (n - 1) := by omega
    exact_mod_cast this
  -- `H_seed` in `X = 2^(n-1)`
  obtain ⟨q, hq, hmod, hlo, hhi⟩ := h p hp hseed ((2 : ℝ) ^ (n - 1)) hX1 hU
  have h2p1 : 1 < 2 * p := by omega
  have hqmod : q % (2 * p) = 1 := by
    have hm := hmod
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt h2p1] at hm
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * p * k + 1 := ⟨q / (2 * p), by
    have := Nat.div_add_mod q (2 * p)
    omega⟩
  have e : 2 * k * p + 1 = 2 * p * k + 1 := by ring
  have e1 : 2 * p * k = 2 * (p * k) := by ring
  have e2 : k * p = p * k := Nat.mul_comm _ _
  have e6 : 2 * k * p = 2 * (p * k) := by ring
  have hN : (2 * k * p + 1).Prime := by
    rw [e]
    exact hq
  have hlo' : 2 ^ (n - 1) < 2 * p * k + 1 := by exact_mod_cast hlo
  have hApk : 2 ^ (n - 2) ≤ p * k := by omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    omega)
  -- `q < 2^n`
  have hW : W p < (2 : ℝ) ^ (n - 1) := by
    unfold W
    have hsq : Real.logb 2 p ^ 2 < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hℓn hℓ0 (by norm_num)
    have a : 2 * (p : ℝ) * Real.logb 2 p ^ 2 < 2 * (p : ℝ) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    have b : ((p * (n ^ 2 + 1) : ℕ) : ℝ) < ((2 ^ (n - 2) : ℕ) : ℝ) := by exact_mod_cast hup
    have c : ((2 ^ (n - 1) : ℕ) : ℝ) = ((2 * 2 ^ (n - 2) : ℕ) : ℝ) := by exact_mod_cast hpowA
    push_cast at b c
    linarith
  have hqlt : 2 * p * k + 1 < 2 ^ n := by
    have c : ((2 ^ n : ℕ) : ℝ) = ((2 * 2 ^ (n - 1) : ℕ) : ℝ) := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by omega
      exact_mod_cast this
    have hreal : ((2 * p * k + 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      rw [c]
      push_cast
      push_cast at hhi
      linarith
    exact_mod_cast hreal
  -- `k_min ≤ k ≤ k_max`
  have hkp1 : k * p ≤ 2 ^ (n - 1) - 1 := by omega
  have hk_le1 : k ≤ (2 ^ (n - 1) - 1) / p := (Nat.le_div_iff_mul_le hp0).2 hkp1
  have hkmin_le : (2 ^ (n - 2) + p - 1) / p ≤ k := by
    have e3 : (k + 1) * p = p * k + p := by ring
    have hlt : (2 ^ (n - 2) + p - 1) / p < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hp0, e3]
      omega
    omega
  have hA_kmin : 2 ^ (n - 2) ≤ p * ((2 ^ (n - 2) + p - 1) / p) := by
    have hdm := Nat.div_add_mod (2 ^ (n - 2) + p - 1) p
    have hlt := Nat.mod_lt (2 ^ (n - 2) + p - 1) hp0
    omega
  have hk_le2 : k ≤ (2 ^ (n - 2) + p - 1) / p + Nat.size p ^ 2 := by
    by_contra hcon
    have hcon' : (2 ^ (n - 2) + p - 1) / p + Nat.size p ^ 2 + 1 ≤ k := by omega
    have hc : (((2 ^ (n - 2) + p - 1) / p : ℕ) : ℝ) + (Nat.size p : ℝ) ^ 2 + 1 ≤ (k : ℝ) := by
      exact_mod_cast hcon'
    have hsq : Real.logb 2 p ^ 2 < (Nat.size p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hℓm hℓ0 (by norm_num)
    have a1 : 2 * (p : ℝ) * ((((2 ^ (n - 2) + p - 1) / p : ℕ) : ℝ) + (Nat.size p : ℝ) ^ 2 + 1) ≤
        2 * (p : ℝ) * k := mul_le_mul_of_nonneg_left hc (by positivity)
    have a2 : 2 * (p : ℝ) * Real.logb 2 p ^ 2 < 2 * (p : ℝ) * (Nat.size p : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    have b1 : ((2 ^ (n - 1) : ℕ) : ℝ) ≤
        ((2 * (p * ((2 ^ (n - 2) + p - 1) / p)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (n - 1) ≤ 2 * (p * ((2 ^ (n - 2) + p - 1) / p)))
    have hhi' : 2 * (p : ℝ) * k + 1 ≤ (2 : ℝ) ^ (n - 1) + 2 * p * Real.logb 2 p ^ 2 := by
      have hh := hhi
      unfold W at hh
      push_cast at hh
      linarith
    push_cast at b1
    linarith
  have hk_max : k ≤ min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + Nat.size p ^ 2) :=
    le_min hk_le1 hk_le2
  -- il test con nove basi è esatto su questo candidato
  have hkD : k < 2 * D n := by
    have hlt : k * p < 2 * D n * p := by
      have e7 : 2 * D n * p = 2 * (D n * p) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have h4D := four_D_lt_L hn
  have h2k : 2 * k < p := by omega
  have hΨ : 2 * k < (Nat.smoothNumbersUpTo (2 * k * p) (23 + 1)).card := by
    have t9 := threshold_B9 hn
    have e5 : 4 * D n = 8 * n ^ 2 * (n ^ 2 + 1) := by
      unfold D
      ring
    have mono := Psi_mono (Y := 2 ^ (n - 1) - 1) (Y' := 2 * k * p) (by omega) 23
    show 2 * k < Psi (2 * k * p) 23
    omega
  obtain ⟨a, ha, ha23, hw1, hw2⟩ := exists_witness hk0 hN hΨ
  have hchk := linkCheck_of_witness hk0 h2k hw1 hw2
  have hk_max' : k ≤ min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2) :=
    hk_max
  have hfin : k < (2 ^ (n - 2) + p - 1) / p +
      (min ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2) + 1 -
        (2 ^ (n - 2) + p - 1) / p) := by
    omega
  unfold landing
  exact scan_isSome hkmin_le hfin (mem_B9 ha ha23) hchk

/-! ### Conclusione -/

/-- **Teorema 1, terminazione (condizionata a `H_seed`).** Per ogni `n ≥ 127` l'algoritmo
`B(n)` restituisce un valore. -/
theorem B_complete (h : HSeed) {n : ℕ} (hn : 127 ≤ n) : ∃ q, B n = some q := by
  have hinit : seed * (n ^ 2 + 1) < 2 ^ (n - 2) := by
    have h1 := two_pow_56_mul_le hn
    have h2 : seed < 2 ^ 56 := by decide +kernel
    calc seed * (n ^ 2 + 1) < 2 ^ 56 * (n ^ 2 + 1) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ ≤ 2 ^ (n - 2) := h1
  obtain ⟨pr, chain, hcl, hpr, hseedpr, hLpr, hup⟩ :=
    climb_complete h hn n seed [] seed_prime le_rfl hinit (Nat.le_add_right _ _)
  have hland := landing_complete h hn hpr hseedpr hLpr hup
  obtain ⟨⟨k, a⟩, hka⟩ := Option.isSome_iff_exists.1 hland
  exact ⟨2 * k * pr + 1, by simp [B, Bcert, hcl, hka]⟩

end ExactPrimes
