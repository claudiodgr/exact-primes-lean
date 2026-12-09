# exact-primes-lean

Formalizzazione in Lean 4 + Mathlib del paper

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or GRH*,
> Zenodo, 8 dicembre 2026, DOI [10.5281/zenodo.24988586](https://doi.org/10.5281/zenodo.24988586).

Versioni fissate: Lean `v4.36.0` (stabile), Mathlib `v4.36.0`. Nessun `native_decide`, nessun
assioma oltre ai tre standard di Lean (`propext`, `Classical.choice`, `Quot.sound`).

## Stato (10 dicembre 2026, dopo la tappa M4)

| Risultato del paper | Dove | Nome Lean | Stato |
|---|---|---|---|
| Lemma 2, correttezza (Pocklington per `N = 2kp+1`) | `Pocklington.lean` | `prime_of_pocklington` | dimostrato |
| Lemma 2, completezza a basi costanti | `Pocklington.lean` | `exists_witness` | dimostrato |
| §3.1, il seme `p₀ = 227290878674737` è primo (catena, base 2) e ha 48 bit | `Seed.lean` | `seed_prime`, `seed_size` | dimostrato |
| Remark 3, la versione originale dell'ipotesi è falsa (`p = 5`, `X = 331`) | `Hypothesis.lean` | `not_HAP` | dimostrato |
| §3.2, enunciato di `H_seed` | `Hypothesis.lean` | `HSeed` | definito (resta un'ipotesi) |
| §3.3, algoritmo `B(n)` eseguibile | `Algorithm.lean` | `B`, `Bcert` | definito; riproduce `q(128)` e i conteggi di catena della Tabella 3 per 128, 256, 512, 1024 |
| Teorema 1, parte incondizionata: l'uscita è un primo di esattamente `n` bit | `Soundness.lean` | `B_sound` | dimostrato |
| §5, `B(128) = q(128)` rieseguito dal kernel | `Examples.lean` | `B_128`, `q128_spec` | dimostrato |
| Corollario 1(1), `2m² < 2^(m-1)` per `m ≥ 9` | `Thresholds.lean` | `two_mul_sq_lt_two_pow` | dimostrato |
| Lemma 1, minorazione del simplesso | `SmoothCount.lean` | `simplex_bound`, `simplex_bound_finset` | dimostrato |
| Corollario 1, soglie `m ≥ 45` e `n ≥ 127` | `Thresholds.lean` | `threshold_B3`, `threshold_B9` | dimostrato |
| Teorema 1, terminazione sotto `H_seed` | `Completeness.lean`, `Main.lean` | `B_complete`, `main_theorem` | dimostrato |
| Tabella per `2 ≤ n ≤ 126`; conteggi `< n³` candidati e `≤ 3n³+9n²` potenze | — | — | da enunciare e dimostrare (M5) |

`ExactPrimes/Audit.lean` stampa, a ogni compilazione, gli assiomi usati da ciascun risultato.
Oggi nessuno dipende da `sorryAx`: nel progetto non ci sono dimostrazioni incomplete.

Il risultato principale è

```lean
theorem main_theorem (h : HSeed) {n : ℕ} (hn : 127 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

cioè il Teorema 1 del paper per `n ≥ 127`, condizionato a `H_seed`.

## Come compilare

```bash
lake exe cache get   # scarica Mathlib già compilata (~7,5 GB su disco), una volta sola
lake build           # compila il progetto (pochi minuti)
```

La guida passo per passo per macOS e VS Code è in [TUTORIAL.md](TUTORIAL.md).

## Struttura

```
ExactPrimes/
  Pocklington.lean   Lemma 2 (entrambe le direzioni)
  Seed.lean          controllo di anello e di catena, primo seme
  Algorithm.lean     B(n): D, L, climb (fase 1), landing (fase 2), Bcert, B
  Soundness.lean     B_sound: l'uscita è sempre un primo di n bit
  Hypothesis.lean    W, U, WindowProp, HSeed, HAP, not_HAP
  SmoothCount.lean   Psi, Lemma 1
  Thresholds.lean    Corollario 1
  Completeness.lean  Teorema 1, terminazione sotto H_seed (passi 1–4 del paper)
  Main.lean          Teorema 1
  Examples.lean      B(128) verificato dal kernel
  Audit.lean         #print axioms
```

## Piano a tappe

**M1 — fatto.** Ambiente, scheletro, Lemma 2, seme, controesempio, algoritmo, correttezza
incondizionata, esempio a 128 bit.

**M2 — fatto. Lemma 1.** Dimostrazione tutta algebrica, senza integrali:

1. induzione sull'insieme dei primi (`simplex_bound_finset`): se `r` è un primo nuovo, i numeri
   fattorizzati su `S ∪ {r}` fino a `X` contengono le copie disgiunte
   `r^j · (fattorizzati su S fino a X / r^j)` per `r^j ≤ X`;
2. disuguaglianza di somma (`pow_succ_le_sum`):
   `L^(t+1) ≤ (t+1) c ∑_{j=0}^{⌊L/c⌋} (L - jc)^t`, per induzione da
   `a^(t+1) - b^(t+1) ≤ (t+1) a^t (a - b)`.

L'enunciato vale per un insieme finito qualsiasi di primi, quindi è più generale di quello del
paper (che usa tutti i primi `≤ b`).

**M3 — fatto. Corollario 1.** Da M2 con `X = 2^k`, perdendo un'unità per passare a
`Ψ(2^k - 1, b)`. I logaritmi si maggiorano con disuguaglianze tra interi (`3^41 ≤ 2^65`,
`5^31 ≤ 2^72`, `7^26 ≤ 2^73`, `11^37 ≤ 2^128`, `13^47 ≤ 2^174`, `17^34 ≤ 2^139`, `19^4 ≤ 2^17`,
`23^21 ≤ 2^95`), abbastanza strette da dare esattamente le soglie `45` e `127` del paper.

**M4 — fatto. Teorema 1, terminazione (`B_complete`).** `Completeness.lean` segue i passi 1–4
del paper: `exists_link_B3` (un gradino), `climb_complete` (tutta la salita, con invariante
`p (n² + 1) < 2^(n-2)`), `landing_complete` (atterraggio). Tre osservazioni:

* nessun caso limite della dimostrazione del paper ha ceduto: la struttura è passata così com'è;
* per `2^(n-1) ≤ U(p)` si usa `log₂ p ≥ n/2 + 20` (da `D² · 2^44 ≤ 2^n`) al posto di
  `log₂ p > 3n/4 - 2`: più debole, ma sufficiente e dimostrabile per induzione;
* `H_seed` viene usata solo in due punti per ciascun primo `p`: in `X = 2p` (salita) e in
  `X = 2^(n-1)` (atterraggio). Il teorema vale quindi anche sotto un'ipotesi più debole,
  ristretta a quei valori di `X`.

**M5 — completamenti.** Tabella certificata per `2 ≤ n ≤ 126` (125 catene generate da script e
controllate dal kernel con `chainCheck`); versione strumentata dell'algoritmo con contatori per
dimostrare `< n³` candidati e `≤ 3n³ + 9n²` potenze modulari; esempi del Remark 2.

**M6 — rifinitura e pubblicazione.** Import minimi al posto di `import Mathlib`, passaggio al
sistema dei moduli (`module`), linter di Mathlib, integrazione continua su GitHub, pagina di
corrispondenza paper ↔ Lean. Eventuale contributo a Mathlib: in
`Mathlib/Tactic/Primality/Producers.lean` c'è un `TODO: add more witness types (Pocklington
variants)`.

### Fuori ambito (da dichiarare nel preprint)

* la complessità in bit `O(n⁴ M(n))`: Mathlib non ha un modello di costo per l'aritmetica a
  precisione multipla; formalizzabili sono i conteggi (M5), non i tempi;
* il §6 (famiglia a moltiplicatori lisci): euristiche, esperimenti e un enunciato asintotico che
  usa il teorema di Chebotarev, assente da Mathlib;
* gli esperimenti numerici (census del seme, 1922 lunghezze): restano calcoli esterni; in Lean si
  possono certificare singoli valori, come `B_128`.

## Scelte di formalizzazione (approvate dall'autore il 9 dicembre 2026)

1. `Ψ(Y, b)` è `(Nat.smoothNumbersUpTo Y (b + 1)).card` (Mathlib usa "fattori primi `< n`").
2. Lemma 1 nella forma chiusa con `⌊X⌋` invece di `⌈X⌉ - 1`: è quella che serve al Corollario 1.
3. Lemma 2: in Lean la correttezza non richiede `p` dispari né `b < N`; la completezza non
   richiede `2k < p`. Sono enunciati leggermente più generali di quelli del paper.
4. `H_seed` è scritta con numeri reali e `Real.logb 2`, come nel paper.
5. `B(n)` è una funzione totale che restituisce `Option`: `none` se una ricerca limitata fallisce.
   La fase 1 ha un tetto di `n` gradini.
6. `linkCheck` richiede `2k < p` anche in fase di atterraggio (nel paper è dimostrato, non
   controllato).

## Riferimenti utili

* Mathlib: `Mathlib/NumberTheory/SmoothNumbers.lean`, `Mathlib/NumberTheory/LucasPrimality.lean`,
  `Mathlib/Tactic/Primality/` (tattica `primality`, certificati di Lucas, `powMod` efficiente per
  il kernel), `Mathlib/Analysis/Complex/ExponentialBounds.lean`.
* [PrimeCert](https://github.com/b-mehta/PrimeCert) (B. Mehta, K. Lau): certificati di
  Pocklington in Lean 4, solo kernel. Qui non è una dipendenza: il criterio per `N = 2kp + 1` è
  ridimostrato in poche righe.
