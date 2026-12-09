# exact-primes-lean

Formalizzazione in Lean 4 + Mathlib del paper

> R. Pillitteri, *Deterministic Generation of Exact n-Bit Primes in Õ(n^5) Time Without AKS or GRH*,
> Zenodo, 8 dicembre 2026, DOI [10.5281/zenodo.24988586](https://doi.org/10.5281/zenodo.24988586).

Versioni fissate: Lean `v4.36.0` (stabile), Mathlib `v4.36.0`. Nessun `native_decide`, nessun
assioma oltre ai tre standard di Lean (`propext`, `Classical.choice`, `Quot.sound`).

## Stato (9 dicembre 2026, fine ricognizione)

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
| Lemma 1, minorazione del simplesso | `SmoothCount.lean` | `simplex_bound` | enunciato, **da dimostrare** (M2) |
| Corollario 1, soglie `m ≥ 45` e `n ≥ 127` | `Thresholds.lean` | `threshold_B3`, `threshold_B9` | enunciati, **da dimostrare** (M3) |
| Teorema 1, terminazione sotto `H_seed` | `Main.lean` | `B_complete`, `main_theorem` | enunciato, **da dimostrare** (M4) |
| Tabella per `2 ≤ n ≤ 126`; conteggi `< n³` candidati e `≤ 3n³+9n²` potenze | — | — | da enunciare e dimostrare (M5) |

`ExactPrimes/Audit.lean` stampa, a ogni compilazione, gli assiomi usati da ciascun risultato:
quelli ancora incompleti si riconoscono perché compare `sorryAx`.

## Come compilare

```bash
# una volta sola: installa elan (gestore delle versioni di Lean)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# nella cartella del progetto
lake update          # scarica Mathlib e, in automatico, la sua cache precompilata (~7,5 GB su disco)
lake build           # compila il progetto (pochi minuti)
```

Su macOS conviene installare VS Code con l'estensione "Lean 4": apre i file `.lean` mostrando
passo per passo ciò che resta da dimostrare, e installa elan da sola.

## Struttura

```
ExactPrimes/
  Pocklington.lean   Lemma 2 (entrambe le direzioni)
  Seed.lean          controllo di anello e di catena, primo seme
  Algorithm.lean     B(n): D, L, climb (fase 1), landing (fase 2), Bcert, B
  Soundness.lean     B_sound: l'uscita è sempre un primo di n bit
  Hypothesis.lean    W, U, WindowProp, HSeed, HAP, not_HAP
  SmoothCount.lean   Psi, Lemma 1 (da dimostrare)
  Thresholds.lean    Corollario 1 (in parte da dimostrare)
  Main.lean          Teorema 1 (da dimostrare la terminazione)
  Examples.lean      B(128) verificato dal kernel
  Audit.lean         #print axioms
```

## Piano a tappe

**M1 — fatto.** Ambiente, scheletro, Lemma 2, seme, controesempio, algoritmo, correttezza
incondizionata, esempio a 128 bit.

**M2 — Lemma 1 (`simplex_bound`).** È il pezzo più lungo tra quelli incondizionati. Strategia,
tutta algebrica (nessun integrale):

1. induzione sull'insieme dei primi: se `r` è un primo nuovo, i numeri lisci su `S ∪ {r}` fino a
   `X` contengono le copie disgiunte `r^j · (lisci su S fino a X / r^j)` per `r^j ≤ X`
   (Mathlib ha già `Nat.equivProdNatFactoredNumbers` per l'unicità);
2. disuguaglianza di somma: `∑_{j=0}^{⌊L/c⌋} (L - jc)^t ≥ L^(t+1) / ((t+1) c)`, per telescopia
   da `a^(t+1) - b^(t+1) ≤ (t+1) a^t (a - b)`;
3. incollaggio con `L = ln X`, `c = ln r`.

**M3 — Corollario 1 (`threshold_B3`, `threshold_B9`).** Da M2 con `X = 2^m` (meno 1, perché
`2^m` stesso è liscio: il margine basta, controllato numericamente: 4125,8 contro 4050 a
`m = 45`; 2 123 426 587 contro 2 081 286 160 a `n = 127`). Servono:

* limiti numerici dei logaritmi: per 2, 3, 5 ci sono già in Mathlib
  (`Real.log_two_gt_d9` e simili); per 7, 11, 13, 17, 19, 23 si ricavano da disuguaglianze tra
  interi del tipo `r^a ≤ 2^b`;
* monotonia in `n` del confronto polinomiale (grado 3 contro 2, grado 9 contro 4).

**M4 — Teorema 1, terminazione (`B_complete`).** Seguendo i passi 1–4 della dimostrazione:

1. disuguaglianze (4.1) per `n ≥ 127`: `p₀ < L`, `4D < L`, `L < 2^(n-2)`;
2. un gradino della fase 1: `H_seed` in `X = 2p` dà un primo `2kp+1` con `k ≤ m²`;
   `exists_witness` + `threshold_B3` garantiscono che la scansione con `{2,3,5}` lo trovi (o ne
   trovi uno prima); il numero di bit cresce;
3. il limite di gradini (`fuel = n`) basta;
4. finestra di atterraggio (4.2) e applicazione di `H_seed` in `X = 2^(n-1)`, con la verifica
   `X ≤ U(p)`; `k ∈ [k_min, k_max]`; `threshold_B9`.

È la tappa con più rischio: molti passaggi tra numeri reali (`log₂ p`) e naturali (`bit p`).
Se la formalizzazione dovesse inciampare in un caso limite della dimostrazione, lo scopriremo qui.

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

## Scelte di formalizzazione da far approvare all'autore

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
