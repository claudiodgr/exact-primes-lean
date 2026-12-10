module

public import ExactPrimes.Main
public import ExactPrimes.Examples

/-!
# Gli enunciati del preprint, uno per uno

Questo è il file da confrontare riga per riga con il PDF:

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or
> GRH*, Zenodo, 2026, DOI 10.5281/zenodo.24988586.

Ogni enunciato ha le stesse ipotesi e la stessa tesi del paper e porta lo stesso numero. Le
dimostrazioni rimandano al "macchinario" degli altri file.

Dizionario minimo:

* `Psi Y b` è `Ψ(Y, b)`: gli interi `m` con `1 ≤ m ≤ Y` i cui fattori primi sono tutti `≤ b`
  (vedi `psi_def`);
* `Nat.primesBelow (b + 1)` è l'insieme dei primi `≤ b`, cioè `r₁ < … < r_t`;
* `⌈X⌉₊` è la parte intera superiore, `Real.log` è `ln`, `Real.logb 2` è `log₂`;
* `B n = some q` significa "l'algoritmo `B(n)` termina e restituisce `q`".

Non formalizzati: i costi in operazioni sui bit (`O(n⁴ M(n))`, `O(n² M(n))`), i valori
approssimati e i censimenti numerici del Remark 3 e del §5 (delle lunghezze generate sono
verificate quelle fino a 140; della Tabella 3 la riga 128), la Tabella 1 e tutto il §6.
-/

@[expose] public section

namespace ExactPrimes.Paper

open ExactPrimes

/-! ## §2. Numeri lisci e certificazione a basi costanti -/

/-- Definizione di `Ψ(Y, b)`: "il numero di interi positivi `≤ Y` i cui fattori primi sono tutti
`≤ b` (compreso 1)". -/
theorem psi_def {Y b m : ℕ} :
    m ∈ Nat.smoothNumbersUpTo Y (b + 1) ↔ 1 ≤ m ∧ m ≤ Y ∧ ∀ r, r.Prime → r ∣ m → r ≤ b :=
  mem_smoothNumbersUpTo_iff

/-- **Lemma 1** (minorazione del simplesso; Konyagin–Pomerance, Lemma 2.2), equazione (2.1).
Siano `r₁ < … < r_t` tutti i primi fino a `b`. Per ogni reale `X > 1`,
`Ψ(⌈X⌉ - 1, b) ≥ (ln X)^t / (t! ∏ ln rᵢ)`. -/
theorem lemma1 (b : ℕ) (X : ℝ) (hX : 1 < X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi (⌈X⌉₊ - 1) b : ℝ) :=
  simplex_bound_lt b X hX

/-- **Lemma 1, seconda frase.** "In particolare, per ogni intero `X ≥ 2`, il membro sinistro è
`Ψ(X - 1, b)`." -/
theorem lemma1_integer (b X : ℕ) (hX : 2 ≤ X) :
    Real.log X ^ (Nat.primesBelow (b + 1)).card /
        ((Nat.primesBelow (b + 1)).card.factorial * ∏ r ∈ Nat.primesBelow (b + 1), Real.log r) ≤
      (Psi (X - 1) b : ℝ) := by
  have h := simplex_bound_lt b (X : ℝ) (by exact_mod_cast hX)
  rwa [Nat.ceil_natCast] at h

/-- **Remark 1.** Per `X = 5/2` e `b = 2`: `Ψ(3/2, 2) = Ψ(1, 2) = 1 < log₂(5/2)`, mentre
`Ψ(⌈5/2⌉ - 1, 2) = Ψ(2, 2) = 2`. -/
theorem remark1 : Psi 1 2 = 1 ∧ (1 : ℝ) < Real.logb 2 (5 / 2) ∧
    ⌈(5 / 2 : ℝ)⌉₊ - 1 = 2 ∧ Psi 2 2 = 2 := by
  have hceil : ⌈(5 / 2 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨by decide +kernel, ?_, by omega, by decide +kernel⟩
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

/-- **Lemma 2** (criterio di Pocklington a basi costanti), con il test (2.2). Sia `p` un primo
dispari, `k ≥ 1`, `N = 2kp + 1` e `b < N` un primo. Se `2k < p` e `Ψ(N - 1, b) > 2k`, allora
`N` è primo se e solo se esiste un primo `a ≤ b` con
`a^(N-1) ≡ 1 (mod N)` e `gcd(a^(2k) - 1, N) = 1`.

Le ipotesi "`p` dispari" e "`b` primo, `b < N`" sono riportate per fedeltà al testo: la
dimostrazione non le usa. -/
theorem lemma2 {p k b : ℕ} (hp : p.Prime) (_hodd : Odd p) (hk : 1 ≤ k) (_hb : b.Prime)
    (_hbN : b < 2 * k * p + 1) (hkp : 2 * k < p) (hΨ : 2 * k < Psi (2 * k * p) b) :
    (2 * k * p + 1).Prime ↔
      ∃ a, a.Prime ∧ a ≤ b ∧ a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1] ∧
        Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1 :=
  ⟨fun hN => exists_witness hk hN hΨ,
    fun ⟨_, _, _, h1, h2⟩ => prime_of_pocklington hp hk hkp h1 h2⟩

/-- **Remark 2(a).** Per `p` dispari la correttezza di (2.2) vale fino a `k ≤ 2p`. -/
theorem remark2a {p k a : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) (hkp : k ≤ 2 * p)
    (h1 : a ^ (2 * k * p) ≡ 1 [MOD 2 * k * p + 1])
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) : (2 * k * p + 1).Prime :=
  prime_of_pocklington_odd hp hodd hk hkp h1 h2

/-- **Remark 2(b).** La lista di basi deve contenere tutti i primi fino a `b`: con la sola base
17, per `p = 7`, `k = 2`, `N = 29` (primo) il test fallisce, perché `17⁴ ≡ 1 (mod 29)`. -/
theorem remark2b : (2 * 2 * 7 + 1).Prime ∧ 17 ^ (2 * 2) % (2 * 2 * 7 + 1) = 1 ∧
    Nat.gcd (17 ^ (2 * 2) - 1) (2 * 2 * 7 + 1) ≠ 1 :=
  ⟨by norm_num, by norm_num, by decide⟩

/-- **Corollario 1(1).** Per ogni intero `m ≥ 45`: `Ψ(2^m - 1, 5) > 2m²` e `2m² < 2^(m-1)`. -/
theorem corollary1_part1 {m : ℕ} (hm : 45 ≤ m) :
    2 * m ^ 2 < Psi (2 ^ m - 1) 5 ∧ 2 * m ^ 2 < 2 ^ (m - 1) :=
  ⟨threshold_B3 hm, two_mul_sq_lt_two_pow (by omega)⟩

/-- **Corollario 1(2).** Per ogni intero `n ≥ 127`: `Ψ(2^(n-1) - 1, 23) > 8n²(n² + 1)`. -/
theorem corollary1_part2 {n : ℕ} (hn : 127 ≤ n) :
    8 * n ^ 2 * (n ^ 2 + 1) < Psi (2 ^ (n - 1) - 1) 23 :=
  threshold_B9 hn

/-! ## §3. Catena del seme, ipotesi `H_seed`, algoritmo `B(n)` -/

/-- **§3.1.** `p₀ = 227 290 878 674 737` ha 48 bit ed è primo. -/
theorem seed_facts : seed = 227290878674737 ∧ Nat.size seed = 48 ∧ seed.Prime :=
  ⟨rfl, seed_size, seed_prime⟩

/-- **§3.1.** Da 2, con i moltiplicatori `1, 1, 1, 1, 3, 3, 6, 6, 15, 14, 1, 6, 30, 8, 24`, si
arriva a `p₀` in 15 passi, e ogni moltiplicatore è il più piccolo `k ≥ 1` per cui `2kp + 1` è
primo. -/
theorem seed_chain : linksOK 2 seedLinks seed = true ∧
    ∀ pk ∈ seedLinks, ∀ j, 1 ≤ j → j < pk.2 → ¬ (2 * j * pk.1 + 1).Prime :=
  ⟨seedLinks_chain, seed_multipliers_minimal⟩

/-- **§3.1.** "La primalità di 5 si controlla direttamente e i restanti 14 anelli soddisfano
`2k < p` e si certificano con (2.2) usando la base `a = 2`." -/
theorem seed_chain_certified : Nat.Prime 5 ∧ seedChain.length = 14 ∧
    (∀ ka ∈ seedChain, ka.2 = 2) ∧ chainCheck 5 seedChain = true ∧
    chainEnd 5 seedChain = seed :=
  ⟨by norm_num, rfl, by decide, seedChain_check, seedChain_end⟩

/-- **Ipotesi 1 (`H_seed`)**, scritta per esteso. Con `W(p) = 2p (log₂ p)²` e
`U(p) = p (log₂ p)⁵`: per ogni primo `p ≥ p₀` e ogni reale `X ∈ [2p, U(p)]`, l'intervallo
`(X, X + W(p)]` contiene almeno un primo `q ≡ 1 (mod 2p)`. -/
theorem hypothesis1_iff : HSeed ↔
    ∀ p : ℕ, p.Prime → 227290878674737 ≤ p → ∀ X : ℝ, 2 * (p : ℝ) ≤ X →
      X ≤ p * Real.logb 2 p ^ 5 →
      ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD 2 * p] ∧ X < q ∧ (q : ℝ) ≤ X + 2 * p * Real.logb 2 p ^ 2 :=
  Iff.rfl

/-- **Remark 3.** L'enunciato senza soglia, per tutti i primi `p ≥ 3`, è falso: per `p = 5` e
`X = 331` i cinque interi `≡ 1 (mod 10)` della finestra sono tutti composti. -/
theorem remark3 : ¬ HAP ∧ 341 = 11 * 31 ∧ 351 = 3 ^ 3 * 13 ∧ 361 = 19 ^ 2 ∧ 371 = 7 * 53 ∧
    381 = 3 * 127 :=
  ⟨not_HAP, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **§3.3, passo 1.** La tabella a 125 voci per `2 ≤ n ≤ 126`: ogni voce è un primo di
esattamente `n` bit, e la tabella è quella della regola di riferimento. -/
theorem table_facts :
    (∀ n, 2 ≤ n → n ≤ 126 → (q n).Prime ∧ 2 ^ (n - 1) ≤ q n ∧ q n < 2 ^ n) ∧
      (List.range' 2 125).all smallRuleOK = true :=
  ⟨q_spec, q_rule⟩

/-! ## §4. Teorema principale -/

/-- **Teorema 1, enunciato principale.** Si assuma `H_seed`. Per ogni intero `n ≥ 2`,
l'algoritmo `B(n)` termina e restituisce un primo `q` con `2^(n-1) ≤ q < 2^n`. -/
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n :=
  main_theorem h hn

/-- **Teorema 1, "insieme a un certificato di primalità"** (`n ≥ 127`). Il primo restituito è
accompagnato dalla catena di terne `(pᵢ, kᵢ, aᵢ)`, che supera il verificatore. -/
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

/-- **Teorema 1, "la verifica del certificato è incondizionata".** Se il verificatore accetta,
`q` è un primo di esattamente `n` bit. Senza usare `H_seed`. -/
theorem theorem1_verification {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)}
    (h : verifyCert n q cert = true) : q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n :=
  verifyCert_sound h

/-- **Teorema 1, passo 5: "gli `O(n)` anelli registrati".** Il certificato restituito contiene
al più `n - 48` terne: il seme ha 48 bit e ogni gradino ne aggiunge almeno uno. Il verificatore
controlla quindi i 14 anelli fissi del seme e al più `n - 48` anelli registrati, con una sola
base ciascuno. Senza usare `H_seed`. -/
theorem theorem1_certificate_length {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : Bcert n = some (q, cert)) : cert.length ≤ n - 48 :=
  Bcert_length_le hn h

/-- **Teorema 1, conteggi** (`n ≥ 127`, senza usare `H_seed`). La generazione esamina meno di `n³`
candidati ed esegue al più `3n³ + 9n²` potenze modulari. -/
theorem theorem1_counts {n : ℕ} (hn : 127 ≤ n) :
    candidates n < n ^ 3 ∧ modPowers n ≤ 3 * n ^ 3 + 9 * n ^ 2 :=
  ⟨candidates_lt hn, modPowers_le hn⟩

/-- **Teorema 1, "tutti i candidati sono `< 2^n`".** In fase 1 (`p < L`, `k ≤ (bit p)²`) e in
fase 2 (`k ≤ ⌊(2^(n-1) - 1) / p⌋`). -/
theorem theorem1_candidates_lt {n p k : ℕ} (hn : 2 ≤ n) (hp0 : 0 < p) :
    (p < L n → k ≤ bit p ^ 2 → 2 * k * p + 1 < 2 ^ n) ∧
      (k ≤ (2 ^ (n - 1) - 1) / p → 2 * k * p + 1 < 2 ^ n) :=
  ⟨fun hlt hk => phase1_candidate_lt hn hp0 hlt hk,
    fun hk => phase2_candidate_lt (by omega) hp0 hk⟩

/-- **Equazione (4.1).** Per `n ≥ 127`: `log₂ D < n/4` e
`L ≥ A_n > 2^(3n/4 - 2) > p₀`, `4D < L`, `L < 2^(n-2)`.

Le disuguaglianze con esponente frazionario sono scritte tra interi elevando alla quarta:
`log₂ D < n/4` è `D⁴ < 2^n`; `L > 2^(3n/4 - 2)` è `2^(3n-8) < L⁴`; `2^(3n/4 - 2) > p₀` è
`p₀⁴ < 2^(3n-8)`. -/
theorem eq_4_1 {n : ℕ} (hn : 127 ≤ n) :
    D n ^ 4 < 2 ^ n ∧ 2 ^ (3 * n - 8) < L n ^ 4 ∧ seed ^ 4 < 2 ^ (3 * n - 8) ∧ seed < L n ∧
      4 * D n < L n ∧ L n < 2 ^ (n - 2) :=
  ⟨D_pow_four_lt hn, two_pow_lt_L_pow_four hn, seed_pow_four_lt hn, seed_lt_L hn,
    four_D_lt_L hn, L_lt hn⟩

/-- **Equazione (4.2).** Il primo `p_r` raggiunto dalla fase 1 soddisfa
`L ≤ p_r < 2^(n-2) / (n² + 1)`. -/
theorem eq_4_2 {n p : ℕ} {chain : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : climb (L n) n seed [] = some (p, chain)) :
    L n ≤ p ∧ p * (n ^ 2 + 1) < 2 ^ (n - 2) :=
  ExactPrimes.eq_4_2 hn h

/-- **Equazione (4.3).** `6 ∑_{m=1}^{n-1} m² + 18n² < 2n³ + 18n² ≤ 3n³ + 9n²` (per `n ≥ 9`). -/
theorem eq_4_3 {n : ℕ} (hn : 9 ≤ n) :
    6 * ∑ m ∈ Finset.Ico 1 n, m ^ 2 + 18 * n ^ 2 < 2 * n ^ 3 + 18 * n ^ 2 ∧
      2 * n ^ 3 + 18 * n ^ 2 ≤ 3 * n ^ 3 + 9 * n ^ 2 :=
  ExactPrimes.eq_4_3 hn

/-! ## §5. Valori riportati -/

/-- **§5.** `q(64) = 9 223 372 646 902 029 691` (dalla tabella) e
`q(128) = 170 141 426 337 963 142 862 402 703 992 910 670 807` (dall'algoritmo). -/
theorem section5_values : B 64 = some 9223372646902029691 ∧
    B 128 = some 170141426337963142862402703992910670807 := by
  refine ⟨?_, B_128⟩
  unfold B
  simp only [show (64 : ℕ) ≤ 126 by norm_num, ↓reduceIte, q_64]

/-- **Tabella 3, riga `n = 128`.** 10 + 1 gradini, 372 candidati, base `a = 2` su ogni anello. -/
theorem table3_128 : candidates 128 = 372 ∧
    (Bcert 128).map (fun x => x.2.length) = some 11 ∧
    (Bcert 128).map (fun x => x.2.all (fun t => t.2.2 == 2)) = some true := by
  refine ⟨candidates_128, ?_, ?_⟩ <;> rw [Bcert_128] <;> rfl

/-- **§5, "All 139 lengths 2 ≤ n ≤ 140 were generated and verified".** Per ogni `2 ≤ n ≤ 140`
l'algoritmo restituisce un primo di esattamente `n` bit. **Senza usare `H_seed`**: per queste
lunghezze non serve, perché il calcolo è eseguito e ricontrollato dal nucleo di Lean. -/
theorem section5_all_lengths {n : ℕ} (h2 : 2 ≤ n) (h140 : n ≤ 140) :
    ∃ r, B n = some r ∧ r.Prime ∧ 2 ^ (n - 1) ≤ r ∧ r < 2 ^ n :=
  all_lengths_le_140 h2 h140

/-- **§5.** Per `127 ≤ n ≤ 140` il certificato esiste, supera il verificatore e usa la base
`a = 2` su ogni anello (senza usare `H_seed`). -/
theorem section5_certificates {n : ℕ} (h127 : 127 ≤ n) (h140 : n ≤ 140) :
    ∃ r cert, Bcert n = some (r, cert) ∧ verifyCert n r cert = true ∧ ∀ t ∈ cert, t.2.2 = 2 := by
  obtain ⟨r, cert, hB, hbase⟩ := Bcert_of_le_140 h127 h140
  exact ⟨r, cert, hB, Bcert_verifies h127 hB, hbase⟩

/-- **§5.** La base 2 non basta in generale: per il primo di 49 bit `p = 430089224920139` e
`k = 832 ≤ 49²`, il numero `N = 2kp + 1 = 715668470267111297` è primo con
`2^1664 ≡ 1 (mod N)`; serve la base 3. -/
theorem section5_base3 : Nat.Prime 430089224920139 ∧ Nat.size 430089224920139 = 49 ∧
    832 ≤ 49 ^ 2 ∧ 2 * 832 * 430089224920139 + 1 = 715668470267111297 ∧
    Nat.Prime 715668470267111297 ∧ 2 ^ 1664 % 715668470267111297 = 1 ∧
    cert22 430089224920139 832 2 = false ∧ cert22 430089224920139 832 3 = true :=
  ⟨base3_p_prime, base3_details.1, base3_details.2.1, base3_details.2.2, base3_example⟩

end ExactPrimes.Paper
