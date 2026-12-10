# exact-primes-lean

Formalizzazione in Lean 4 + Mathlib del paper

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or GRH*,
> Zenodo, 8 dicembre 2026, DOI [10.5281/zenodo.24988586](https://doi.org/10.5281/zenodo.24988586).

Versioni fissate: Lean `v4.36.0` (stabile), Mathlib `v4.36.0`. Nessun `native_decide`, nessun
`sorry`, nessun assioma oltre ai tre standard di Lean (`propext`, `Classical.choice`,
`Quot.sound`). L'unica ipotesi matematica è quella del paper, `H_seed`.

## Da dove cominciare

* **[`ExactPrimes/Paper.lean`](ExactPrimes/Paper.lean)** raccoglie gli enunciati del paper, uno
  per uno, con la stessa numerazione e le stesse ipotesi. È il file da confrontare riga per riga
  con il PDF.
* **[`TUTORIAL.md`](TUTORIAL.md)** è la guida passo per passo per ricompilare tutto sul proprio
  computer e guardare le dimostrazioni in VS Code.
* **[`Esperimenti.lean`](Esperimenti.lean)** è un file libero per provare (`#eval B 128`, …).

## Corrispondenza paper ↔ Lean (10 dicembre 2026, dopo la tappa M5)

Tutte le righe sono **dimostrate**, tranne `H_seed`, che è l'ipotesi.

| Nel paper | In `Paper.lean` | Note |
|---|---|---|
| Definizione di `Ψ(Y, b)` | `psi_def` | interi `1 ≤ m ≤ Y` con tutti i fattori primi `≤ b` |
| Lemma 1, eq. (2.1) | `lemma1` | per ogni reale `X > 1`, con `⌈X⌉ - 1` |
| Lemma 1, "in particolare" | `lemma1_integer` | per ogni intero `X ≥ 2` |
| Remark 1 | `remark1` | l'esempio `X = 5/2`, `b = 2` |
| Lemma 2, test (2.2) | `lemma2` | "se e solo se", con tutte le ipotesi del testo |
| Remark 2(a) | `remark2a` | `p` dispari, `k ≤ 2p` |
| Remark 2(b) | `remark2b` | `p = 7`, `k = 2`, `N = 29`, base 17 |
| Corollario 1(1) | `corollary1_part1` | `m ≥ 45` |
| Corollario 1(2) | `corollary1_part2` | `n ≥ 127` |
| §3.1, il seme `p₀` | `seed_facts` | valore, 48 bit, primalità |
| §3.1, la catena da 2 a `p₀` | `seed_chain`, `seed_chain_certified` | 15 moltiplicatori, ciascuno minimo; 14 anelli con base 2 |
| Ipotesi 1 (`H_seed`) | `hypothesis1_iff` | l'ipotesi scritta per esteso (**non** dimostrata: è l'ipotesi) |
| Remark 3 | `remark3` | falsità della versione senza soglia: `p = 5`, `X = 331` |
| §3.3, tabella per `2 ≤ n ≤ 126` | `table_facts` | 125 primi di esattamente `n` bit, generati dalla regola di riferimento |
| Teorema 1, enunciato principale | `theorem1` | per ogni `n ≥ 2`, sotto `H_seed` |
| Teorema 1, certificato | `theorem1_certificate` | l'uscita supera il verificatore |
| Teorema 1, passo 5: lunghezza del certificato | `theorem1_certificate_length` | al più `n - 48` terne, nessuna ipotesi |
| Teorema 1, verifica incondizionata | `theorem1_verification` | nessuna ipotesi |
| Teorema 1, `< n³` candidati, `≤ 3n³ + 9n²` potenze | `theorem1_counts` | nessuna ipotesi |
| Teorema 1, candidati tutti `< 2^n` | `theorem1_candidates_lt` | fase 1 e fase 2 |
| Equazioni (4.1), (4.2), (4.3) | `eq_4_1`, `eq_4_2`, `eq_4_3` | |
| §5, `q(64)` e `q(128)` | `section5_values` | ricalcolati dal nucleo di Lean |
| Tabella 3, riga `n = 128` | `table3_128` | 10 + 1 gradini, 372 candidati, base 2 su ogni anello |
| §5, tutte le lunghezze `2 ≤ n ≤ 140` | `section5_all_lengths` | primo di esattamente `n` bit, **senza** `H_seed` |
| §5, certificati per `127 ≤ n ≤ 140` | `section5_certificates` | superano il verificatore; base 2 su ogni anello |
| §5, esempio in cui serve la base 3 | `section5_base3` | `p` di 49 bit, `k = 832 ≤ 49²` |

Il risultato principale:

```lean
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

`ExactPrimes/Audit.lean`, a ogni compilazione, passa in rassegna **tutte** le dichiarazioni del
progetto e fa fallire la compilazione se una sola usa un assioma non standard (quindi anche un
`sorry` o un `native_decide`).

## Che cosa non è formalizzato (da dichiarare nel preprint)

* **`H_seed`**: resta un'ipotesi, come nel paper.
* **I costi in operazioni sui bit** (`O(n⁴ M(n))` per la generazione, `O(n² M(n))` per la
  verifica): Mathlib non ha un modello di costo per l'aritmetica a precisione multipla. Sono
  formalizzati i conteggi (candidati e potenze modulari), non i tempi.
* **I valori approssimati e i censimenti numerici** del Remark 3 e del §5 (percentuali, tempi di
  esecuzione, le lunghezze rigenerate oltre 140, le righe 256–2048 della Tabella 3, la colonna
  "Base trials", che dipende dal setaccio preliminare dello script Python): sono calcoli esterni.
  In Lean sono teoremi `q(64)`, `q(128)`, la riga 128 della Tabella 3 e tutte le lunghezze fino
  a 140.
* **La Tabella 1** (soglie esatte di `Ψ`).
* **Il §6** (famiglia a moltiplicatori lisci): euristiche, esperimenti e un enunciato asintotico
  che usa il teorema di Chebotarev, assente da Mathlib.

## Come compilare

```bash
lake exe cache get   # scarica Mathlib già compilata (~7,5 GB su disco), una volta sola
lake build           # compila il progetto (qualche minuto)
```

## Struttura

```
ExactPrimes/
  Paper.lean          GLI ENUNCIATI DEL PAPER, numerati come nel PDF
  Audit.lean          controllo degli assiomi su tutto il progetto

  Pocklington.lean    Lemma 2 (entrambe le direzioni), Remark 2(a)
  SmoothCount.lean    Psi, Lemma 1
  Thresholds.lean     Corollario 1
  Seed.lean           test (2.2), controllo di catena, il seme
  Hypothesis.lean     W, U, HSeed, HAP, controesempio del Remark 3
  Algorithm.lean      B(n) per n ≥ 127: D, L, fase 1 (climb), fase 2 (landing)
  SmallTableData.lean i 125 primi della tabella (dati generati da script)
  SmallTable.lean     tabella per 2 ≤ n ≤ 126, regola di riferimento, definizione di B
  Bounds.lean         disuguaglianze su D e L, equazione (4.1)
  Soundness.lean      verificatore di certificati; l'uscita è sempre un primo di n bit
  Completeness.lean   passi 1–4 della dimostrazione del Teorema 1
  Main.lean           Teorema 1
  Counts.lean         conteggi: candidati e potenze modulari, equazioni (4.2) e (4.3)
  Examples.lean       valori del §5, minimalità dei moltiplicatori del seme
Esperimenti.lean      file libero per provare (non fa parte delle dimostrazioni)
```

## Come è scritta la formalizzazione

Regola seguita: **enunciare come nel paper, dimostrare con gli strumenti più comodi.** In
`Paper.lean` ogni enunciato ha le ipotesi e la tesi del testo; le dimostrazioni rimandano a lemmi
interni, a volte un po' più generali. Punti in cui la scrittura in Lean richiede una scelta
(approvati dall'autore il 9 dicembre 2026, aggiornati con la tappa M5):

1. **`Ψ(Y, b)`** è `(Nat.smoothNumbersUpTo Y (b + 1)).card`: Mathlib dice "fattori primi `< n`",
   quindi "`≤ b`" diventa "`< b + 1`". `psi_def` dimostra che coincide con la definizione del
   paper.
2. **Lemma 1** è enunciato come nel paper (`⌈X⌉ - 1`, `X > 1` reale). La forma con `⌊X⌋` resta
   come lemma interno (`simplex_bound`).
3. **Lemma 2** è enunciato come nel paper, come "se e solo se". Tre ipotesi del testo ("`p`
   dispari", "`b` primo", "`b < N`") compaiono nell'enunciato ma la dimostrazione non le usa.
4. **`H_seed`** è scritta con numeri reali e `Real.logb 2`, come nel paper.
5. **`B(n)`** è una funzione che restituisce `some q` oppure `none` (ricerca fallita): in Lean ogni
   funzione deve terminare, quindi il ciclo "finché `p < L`" della fase 1 ha un tetto di `n`
   giri. Il Teorema 1 dimostra che, sotto `H_seed`, il risultato non è mai `none`.
6. **L'algoritmo applica solo il test (2.2)**, come nel paper. La condizione `2k < p` non viene
   controllata durante la generazione: è dimostrata. La controlla invece il verificatore dei
   certificati, che deve valere senza ipotesi.
7. **Le disuguaglianze con esponenti frazionari** di (4.1) sono scritte tra interi elevando alla
   quarta (per esempio `log₂ D < n/4` diventa `D⁴ < 2^n`).
8. **I conteggi** sono dimostrati su una copia dell'algoritmo che in più conta candidati e prove
   di base; `BcertC_fst` dimostra che la copia restituisce esattamente lo stesso risultato. Come
   nel paper, una prova di base vale due potenze modulari. Per `n ≤ 126` l'algoritmo legge la
   tabella e non esamina candidati, quindi i conteggi sono enunciati per `n ≥ 127`.

## Piano a tappe

* **M1 — fatto.** Ambiente, Lemma 2, seme, controesempio, algoritmo, correttezza dell'uscita.
* **M2 — fatto.** Lemma 1.
* **M3 — fatto.** Corollario 1.
* **M4 — fatto.** Teorema 1, terminazione sotto `H_seed` (per `n ≥ 127`).
* **M5 — fatto.** Enunciati parola per parola (`Paper.lean`); tabella per `2 ≤ n ≤ 126` e quindi
  Teorema 1 per ogni `n ≥ 2`; algoritmo senza controlli in più rispetto al paper; verificatore
  di certificati; conteggi; lunghezza del certificato; equazioni (4.1)–(4.3); Remark 1, 2, 3;
  valori del §5; lunghezze da 2 a 140 senza ipotesi.
* **M6 — da fare: rifinitura e pubblicazione.** Controllo automatico su GitHub a ogni modifica;
  licenza; versione etichettata e archiviata con DOI da citare nel preprint; paragrafo sulla
  formalizzazione per il preprint; eventuale pulizia tecnica (import minimi, sistema dei moduli)
  e contributo a Mathlib (in `Mathlib/Tactic/Primality/Producers.lean` c'è un
  `TODO: add more witness types (Pocklington variants)`).

## Note sulle dimostrazioni

* **Lemma 1.** Tutta algebrica, senza integrali: induzione sull'insieme dei primi
  (`simplex_bound_finset`) e la disuguaglianza
  `L^(t+1) ≤ (t+1) c ∑_{j=0}^{⌊L/c⌋} (L - jc)^t` (`pow_succ_le_sum`).
* **Corollario 1.** I logaritmi si maggiorano con disuguaglianze tra interi (`3^41 ≤ 2^65`,
  `5^31 ≤ 2^72`, `7^26 ≤ 2^73`, `11^37 ≤ 2^128`, `13^47 ≤ 2^174`, `17^34 ≤ 2^139`, `19^4 ≤ 2^17`,
  `23^21 ≤ 2^95`), abbastanza strette da dare esattamente le soglie `45` e `127`.
* **Teorema 1.** La struttura della dimostrazione del paper (passi 1–5) è passata così com'è:
  nessun caso limite ha ceduto. `H_seed` viene usata, per ciascun primo `p`, solo in `X = 2p`
  (salita) e in `X = 2^(n-1)` (atterraggio).
* **Tabella.** I 125 primi sono dati; Lean ne ricontrolla la primalità (per divisioni successive
  fino a 24 bit; oltre, con un anello di Pocklington a partire dalla voce di `⌊n/2⌋ + 2` bit) e
  ricontrolla che siano quelli prodotti dalla regola di riferimento del §3.3.

## Riferimenti utili

* Mathlib: `Mathlib/NumberTheory/SmoothNumbers.lean`, `Mathlib/NumberTheory/LucasPrimality.lean`,
  `Mathlib/Tactic/Primality/` (tattica `primality`, `powMod` efficiente per il nucleo).
* [PrimeCert](https://github.com/b-mehta/PrimeCert) (B. Mehta, K. Lau): certificati di
  Pocklington in Lean 4. Qui non è una dipendenza: il criterio per `N = 2kp + 1` è ridimostrato
  in poche righe.
