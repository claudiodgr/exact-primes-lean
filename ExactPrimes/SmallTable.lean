module

public import ExactPrimes.Algorithm
public import ExactPrimes.SmallTableData

/-!
# Passo 1 dell'algoritmo: la tabella per `2 ≤ n ≤ 126`, e l'algoritmo completo `B(n)`

* `q n` è la voce `q_n` della tabella a 125 voci.
* `q_spec`: ogni voce è un primo di esattamente `n` bit (**senza usare `H_seed`**). Per `n ≤ 24` per
  divisione di prova; per `25 ≤ n ≤ 126` con un anello di Pocklington a partire dalla voce di
  `⌊n/2⌋ + 2` bit.
* `q_rule`: la tabella è quella prodotta dalla "regola di riferimento" del paper (il più piccolo
  primo di `n` bit per `n ≤ 24`; il più piccolo `k` certificato con i primi `≤ 37` altrimenti).
* `B`: l'algoritmo completo, passi 1–4.

I controlli sono eseguiti dal kernel di Lean (`decide +kernel`), senza `native_decide`.
-/

@[expose] public section

namespace ExactPrimes

/-- La voce `q_n` della tabella (`2 ≤ n ≤ 126`). -/
def q (n : ℕ) : ℕ := smallTableData.getD (n - 2) 0

/-- Divisione di prova per i numeri sotto `2^24`: nessun `d ∈ [2, 4096]` con `d² ≤ n` divide `n`. -/
def isPrimeTD (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 4095).all (fun d => decide (n < d * d) || (n % d != 0))

theorem prime_of_isPrimeTD {n : ℕ} (hn : n < 2 ^ 24) (h : isPrimeTD n = true) : n.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hd := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [pow_two] at hsq
  have hn' : n < 4096 * 4096 := by
    have : (2 : ℕ) ^ 24 = 4096 * 4096 := by norm_num
    omega
  have hlt : n.minFac < 4096 := by
    by_contra hge
    have h4 : 4096 ≤ n.minFac := by omega
    have := Nat.mul_le_mul h4 h4
    omega
  have hmem : n.minFac ∈ List.range' 2 4095 := by
    rw [List.mem_range'_1]
    exact ⟨hd.two_le, by omega⟩
  rcases hall _ hmem with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Controllo della voce `n`: numero di bit e primalità (divisione di prova oppure anello di
Pocklington dalla voce di `⌊n/2⌋ + 2` bit). -/
def smallOK (n : ℕ) : Bool :=
  decide (2 ^ (n - 1) ≤ q n) && decide (q n < 2 ^ n) &&
    (if n ≤ 24 then isPrimeTD (q n)
     else
       decide (q n = 2 * (smallLinkData.getD (n - 25) (0, 0)).1 * q (n / 2 + 2) + 1) &&
         linkCheck (q (n / 2 + 2)) (smallLinkData.getD (n - 25) (0, 0)).1
           (smallLinkData.getD (n - 25) (0, 0)).2)

set_option maxRecDepth 100000 in
theorem smallOK_all : (List.range' 2 125).all smallOK = true := by decide +kernel

/-- **Tabella, correttezza.** Per `2 ≤ n ≤ 126` la voce `q n` è un primo di esattamente `n` bit. -/
theorem q_spec : ∀ n, 2 ≤ n → n ≤ 126 → (q n).Prime ∧ 2 ^ (n - 1) ≤ q n ∧ q n < 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h2 h126
    have hok : smallOK n = true :=
      List.all_eq_true.1 smallOK_all n (by rw [List.mem_range'_1]; omega)
    simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlo, hhi⟩, hrest⟩ := hok
    refine ⟨?_, hlo, hhi⟩
    by_cases h24 : n ≤ 24
    · simp only [h24, ↓reduceIte] at hrest
      exact prime_of_isPrimeTD
        (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) h24)) hrest
    · simp only [h24, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨heq, hlink⟩ := hrest
      have hp := (ih (n / 2 + 2) (by omega) (by omega) (by omega)).1
      rw [heq]
      exact prime_of_linkCheck hp hlink

/-- I dodici primi `≤ 37` usati dalla regola di riferimento della tabella. -/
def B12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- La regola di riferimento del paper per la voce `n`: per `n ≤ 24` nessun primo tra `2^(n-1)`
e `q n`; per `n ≥ 25` la scansione crescente dei `k` con `2kp + 1 ∈ [2^(n-1), 2^n)`,
`p = q (⌊n/2⌋ + 2)`, con le basi `≤ 37`, si ferma proprio sulla coppia registrata. -/
def smallRuleOK (n : ℕ) : Bool :=
  if n ≤ 24 then (List.range' (2 ^ (n - 1)) (q n - 2 ^ (n - 1))).all (fun m => !isPrimeTD m)
  else
    scan B12 (q (n / 2 + 2)) ((2 ^ (n - 2) + q (n / 2 + 2) - 1) / q (n / 2 + 2))
        ((2 ^ (n - 1) - 1) / q (n / 2 + 2) + 1 -
          (2 ^ (n - 2) + q (n / 2 + 2) - 1) / q (n / 2 + 2)) ==
      some (smallLinkData.getD (n - 25) (0, 0))

set_option maxRecDepth 100000 in
/-- **Tabella, regola di riferimento.** Tutte le 125 voci rispettano la regola del paper. -/
theorem q_rule : (List.range' 2 125).all smallRuleOK = true := by decide +kernel

/-- **Algoritmo `B(n)` completo** (passi 1–4 del §3.3): tabella per `n ≤ 126`, salita e
atterraggio per `n ≥ 127`. -/
def B (n : ℕ) : Option ℕ := if n ≤ 126 then some (q n) else Blarge n

/-- §5: la voce a 64 bit è il valore `q(64)` riportato nel paper. -/
theorem q_64 : q 64 = 9223372646902029691 := by decide +kernel

end ExactPrimes
