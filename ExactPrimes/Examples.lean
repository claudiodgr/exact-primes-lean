import Mathlib
import ExactPrimes.Counts

/-!
# Fatti numerici puntuali del paper, verificati dal kernel

* §3.1: la catena `2 → 5 → … → p₀` con i moltiplicatori del paper, e il fatto che ogni
  moltiplicatore è il più piccolo possibile (termini iniziali di OEIS A059411).
* §5: `B(128) = q(128)`, il numero di candidati a 128 bit della Tabella 3, e l'esempio in cui la
  base 2 non basta e serve la base 3.

Nessun `native_decide`.
-/

namespace ExactPrimes

open Mathlib.Tactic.Primality (powMod powMod_def)

/-! ### §3.1: la catena del seme -/

/-- Gli anelli `(p, k)` della catena del seme, a partire da 2. -/
def seedLinks : List (ℕ × ℕ) :=
  [(2, 1), (5, 1), (11, 1), (23, 1), (47, 3), (283, 3), (1699, 6), (20389, 6), (244669, 15),
    (7340071, 14), (205521989, 1), (411043979, 6), (4932527749, 30), (295951664941, 8),
    (4735226639057, 24)]

/-- Gli anelli sono concatenati: da `s`, ogni `(p, k)` ha `p` uguale al termine corrente e porta
a `2kp + 1`; alla fine si arriva a `e`. -/
def linksOK : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | s, [], e => s == e
  | s, (p, k) :: rest, e => (s == p) && linksOK (2 * k * p + 1) rest e

/-- **§3.1.** Partendo da 2 con i moltiplicatori `1, 1, 1, 1, 3, 3, 6, 6, 15, 14, 1, 6, 30, 8, 24`
si arriva a `p₀` in 15 passi. -/
theorem seedLinks_chain : linksOK 2 seedLinks seed = true := by decide +kernel

/-- Test di Fermat in base 2: se `2^(N-1) mod N ≠ 1` e `N > 2`, allora `N` non è primo. -/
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

/-- Controllo di minimalità per un anello `(p, k)`: per ogni `1 ≤ j < k` il numero `2jp + 1`
fallisce il test di Fermat in base 2. -/
def minimalOK (pk : ℕ × ℕ) : Bool :=
  decide (0 < pk.1) &&
    (List.range' 1 (pk.2 - 1)).all
      (fun j => powMod 2 (2 * j * pk.1) (2 * j * pk.1 + 1) != 1)

theorem seedLinks_minimal_check : seedLinks.all minimalOK = true := by decide +kernel

/-- **§3.1.** In ogni anello della catena del seme il moltiplicatore è il più piccolo `k ≥ 1`
per cui `2kp + 1` è primo: per ogni `1 ≤ j < k` il numero `2jp + 1` è composto. -/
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

/-! ### §5: valori ed esempi -/

set_option maxRecDepth 100000 in
/-- `B(128)` restituisce esattamente il primo `q(128)` del paper: il kernel riesegue tutta la
ricerca. -/
theorem B_128 : B 128 = some 170141426337963142862402703992910670807 := by decide +kernel

/-- `q(128)` è un primo di esattamente 128 bit. -/
theorem q128_spec : Nat.Prime 170141426337963142862402703992910670807 ∧
    2 ^ 127 ≤ 170141426337963142862402703992910670807 ∧
    170141426337963142862402703992910670807 < 2 ^ 128 :=
  B_sound (by norm_num) B_128

set_option maxRecDepth 100000 in
/-- Tabella 3, riga `n = 128`: i candidati esaminati sono 372. -/
theorem candidates_128 : candidates 128 = 372 := by decide +kernel

/-- Il primo `p = 430089224920139` dell'esempio del §5 (certificato di Lucas). -/
theorem base3_p_prime : Nat.Prime 430089224920139 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 7, 239, 367, 373, 938983] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 41, 347] }])

/-- **§5.** La base 2 non basta sempre: per `p = 430089224920139` e `k = 832` il numero
`N = 715668470267111297` è primo, ma `2^1664 ≡ 1 (mod N)`, quindi la base 2 fallisce il test
(2.2); la base 3 lo supera. -/
theorem base3_example : Nat.Prime 715668470267111297 ∧
    2 ^ 1664 % 715668470267111297 = 1 ∧
    cert22 430089224920139 832 2 = false ∧ cert22 430089224920139 832 3 = true := by
  have hlink : linkCheck 430089224920139 832 3 = true := by decide +kernel
  have hN := prime_of_linkCheck base3_p_prime hlink
  have e : 2 * 832 * 430089224920139 + 1 = 715668470267111297 := by norm_num
  rw [e] at hN
  exact ⟨hN, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ExactPrimes
