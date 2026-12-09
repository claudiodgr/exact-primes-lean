# Guida passo per passo: il progetto sul tuo Mac

Scopo: ricompilare il progetto sul tuo computer, cioè far ricontrollare al tuo Mac tutte le
dimostrazioni, e imparare a guardarle in VS Code. Non serve saper scrivere Lean.

Ogni passo dice **cosa fai** e **cosa ottieni**. Se ciò che ottieni è diverso, vai alla
sezione 8.

---

## 1. Preparazione (una volta sola, circa 20 minuti)

### Passo 1 — Apri il Terminale

- **Cosa fai:** `Cmd+Spazio`, scrivi `Terminale`, Invio.
- **Cosa ottieni:** una finestra in cui scrivere comandi. Ogni comando si conferma con Invio.

### Passo 2 — Controlla git

- **Cosa fai:** scrivi `git --version`
- **Cosa ottieni:** una riga come `git version 2.39.5`. Se invece compare una finestra che
  propone di installare gli "strumenti da riga di comando", accetta, aspetta la fine e ripeti.

### Passo 3 — Controlla elan

`elan` è il programma che scarica e tiene in ordine le versioni di Lean.

- **Cosa fai:** scrivi `elan --version`
- **Cosa ottieni:** una riga come `elan 4.5.0`.
- **Se compare `command not found`:** incolla questa riga, premi Invio e, alla domanda, scegli
  l'installazione predefinita (tasto `1`, poi Invio):

  ```bash
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
  ```

  Poi **chiudi e riapri il Terminale** e ripeti `elan --version`.

Non devi installare altro: la versione giusta di Lean (4.36.0) e Mathlib arrivano nei passi 5
e 6. Servono circa 11 GB liberi su disco.

### Passo 4 — Scarica il progetto da GitHub

Il repository è privato, quindi GitHub deve riconoscerti. Il modo più semplice è farlo fare a
VS Code.

- **Cosa fai:**
  1. apri VS Code;
  2. `Cmd+Shift+P`, scrivi `Git: Clone`, Invio;
  3. scegli **Clone from GitHub**; la prima volta si apre il browser per l'accesso: autorizza;
  4. scegli `claudiodgr/exact-primes-lean`;
  5. scegli la cartella dove metterlo (per esempio *Documenti*);
  6. alla domanda finale scegli **Open**.
- **Cosa ottieni:** VS Code aperto sulla cartella `exact-primes-lean`, con l'elenco dei file a
  sinistra (`ExactPrimes`, `README.md`, `TUTORIAL.md`, …).
- **Attenzione:** per ora non aprire i file `.lean`. Prima va scaricata Mathlib (passo 5).

### Passo 5 — Scarica Mathlib già compilata

- **Cosa fai:** in VS Code apri il terminale interno con il menu *Terminal → New Terminal*
  (compare in basso, già posizionato nella cartella giusta) e scrivi:

  ```bash
  lake exe cache get
  ```

- **Cosa ottieni:** la prima volta alcune righe sul download di Lean 4.36.0, poi lo
  scaricamento di circa 9.000 file e, alla fine, `Completed successfully`. Con una buona
  connessione sono 5–10 minuti. Da questo momento nella cartella c'è una sottocartella `.lake`
  di circa 7,5 GB: è Mathlib, la biblioteca di matematica su cui poggia il progetto.

### Passo 6 — Fai ricontrollare tutto al tuo Mac

- **Cosa fai:** nello stesso terminale scrivi:

  ```bash
  lake build
  ```

- **Cosa ottieni:** dopo 1–3 minuti, una serie di righe come

  ```
  'ExactPrimes.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  e infine `Build completed successfully`.
- **Che cosa significa:** il nucleo di Lean, sul tuo computer, ha riletto e accettato ogni
  passaggio di ogni dimostrazione. È una verifica indipendente da quella fatta sul cloud.

Due cose da **non** fare:

- non lanciare `lake update`: cambierebbe la versione di Mathlib fissata dal progetto;
- se VS Code mostra "Building Mathlib…" con migliaia di file, sta ricompilando Mathlib da zero
  (ore): chiudi VS Code, rifai il passo 5 dal Terminale e riapri.

---

## 2. Guardare una dimostrazione in VS Code

- **Cosa fai:** nell'elenco a sinistra apri `ExactPrimes/Audit.lean`.
- **Cosa ottieni:** a destra compare il pannello **Lean Infoview**. Se non c'è:
  `Cmd+Shift+P`, scrivi `Lean 4: Infoview: Toggle Infoview`, Invio.

Come leggere i segnali:

| Segnale | Significato |
|---|---|
| barra arancione sul margine sinistro | Lean sta ancora controllando quelle righe: aspetta |
| nessuna sottolineatura, barra sparita | il file è verificato |
| sottolineatura gialla | avviso; su un teorema con `sorry` vuol dire "dimostrazione mancante" |
| sottolineatura rossa | errore: quella dimostrazione non è accettata |

Tre gesti utili:

- **cursore su una riga di una dimostrazione:** l'Infoview mostra le ipotesi disponibili e,
  dopo il simbolo `⊢`, ciò che resta da dimostrare in quel punto;
- **mouse sopra un nome:** compare il suo enunciato;
- **`Cmd+clic` su un nome:** salti a dove è definito (anche dentro Mathlib); per tornare
  indietro `Ctrl+-`.

---

## 3. Giro guidato (15 minuti)

Segui l'ordine: è lo stesso del paper.

1. **`Audit.lean` — il cruscotto.** Metti il cursore su `#print axioms main_theorem`.
   *Ottieni:* `depends on axioms: [propext, Classical.choice, Quot.sound]`. Sono i tre assiomi
   standard di Lean: significa che la dimostrazione è completa. Se ci fosse un buco, nell'elenco
   comparirebbe `sorryAx`.
2. **`Pocklington.lean` — Lemma 2.** Leggi l'enunciato di `prime_of_pocklington` (le righe
   prima di `:= by`), poi clicca su righe diverse della dimostrazione e guarda l'Infoview
   cambiare.
3. **`Seed.lean` — il seme.** `seedChain` è la catena del §3.1; `seed_prime` dice che `p₀` è
   primo. *Prova:* cambia un `24` in `25` dentro `seedChain`. *Ottieni:* `seedChain_end` si
   sottolinea di rosso, perché la catena non arriva più a `p₀`. Annulla con `Cmd+Z`.
4. **`Algorithm.lean` — l'algoritmo `B(n)`.** *Prova:* in fondo, subito prima di
   `end ExactPrimes`, aggiungi la riga `#eval B 128`. *Ottieni:* nell'Infoview il primo di 128
   bit del paper, `170141426337963142862402703992910670807`. Prova anche
   `#eval (Bcert 256).map (fun x => x.2.length)`: ottieni `some 33`, il numero di anelli della
   catena. Poi cancella le righe.
5. **`Soundness.lean` — `B_sound`.** Qualunque cosa `B n` restituisca è un primo di
   esattamente `n` bit, senza ipotesi.
6. **`Hypothesis.lean` — l'ipotesi.** `HSeed` è l'ipotesi del paper (resta un'ipotesi);
   `not_HAP` è il teorema "la versione originale era falsa" con `p = 5`, `X = 331`.
7. **`SmoothCount.lean` e `Thresholds.lean` — Lemma 1 e Corollario 1.** In `Thresholds.lean`
   guarda `threshold_B3` e `threshold_B9`: sono le soglie `m ≥ 45` e `n ≥ 127`.
8. **`Completeness.lean` — la parte nuova (tappa M4).** Contiene i passi 1–4 della
   dimostrazione del Teorema 1:
   - `exists_link_B3`: un gradino della salita esiste sempre (Passo 2);
   - `climb_complete`: la salita arriva in fondo e cade nella finestra giusta (Passo 3);
   - `landing_complete`: l'atterraggio trova un primo di `n` bit (Passo 4);
   - `B_complete`: quindi `B(n)` restituisce sempre qualcosa.
   Nota la prima ipotesi di tutti e quattro: `(h : HSeed)`. È il modo in cui Lean scrive
   "supponendo `H_seed`".
9. **`Main.lean` — il Teorema 1.** `main_theorem` mette insieme `B_complete` e `B_sound`.
   È il risultato finale: vedi la sezione 5 per leggerlo parola per parola.

---

## 4. Cosa puoi toccare senza paura

Tutto: le modifiche restano sul tuo Mac finché non le carichi tu.

- **Per provare:** aggiungi righe `#eval …` o `#check nome` (mostra l'enunciato di `nome`).
- **Per vedere un errore:** cambia un numero in un enunciato e guarda cosa diventa rosso.
- **Per tornare allo stato originale:** `Cmd+Z`, oppure nel terminale

  ```bash
  git restore .
  ```

  che annulla tutte le modifiche non salvate su git.

---

## 5. Leggere un enunciato Lean

Un teorema ha la forma

```
theorem nome (ipotesi…) : tesi := by dimostrazione
```

La parte da controllare con i propri occhi è `(ipotesi…) : tesi`. Lean garantisce che la
dimostrazione dimostra *quell'enunciato*; che l'enunciato dica ciò che dice il paper lo deve
controllare una persona.

Esempio, il teorema finale:

```lean
theorem main_theorem (h : HSeed) {n : ℕ} (hn : 127 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

Si legge: *supponendo `H_seed`* (`h : HSeed`), *per ogni naturale `n`* (`{n : ℕ}`) *con
`n ≥ 127`* (`hn : 127 ≤ n`), *esiste `q` tale che* (`∃ q,`) *l'algoritmo restituisce `q`*
(`B n = some q`) *e* (`∧`) *`q` è primo e `2^(n-1) ≤ q < 2^n`*.

| In Lean | Significa |
|---|---|
| `(hp : p.Prime)` | ipotesi, di nome `hp`: `p` è primo |
| `(h : HSeed)` | ipotesi: vale `H_seed` |
| `a ^ (2 * k * p) ≡ 1 [MOD N]` | `a^(2kp) ≡ 1 (mod N)` |
| `Nat.gcd x N = 1` | `gcd(x, N) = 1` |
| `∀`, `∃`, `→`, `∧`, `¬` | per ogni, esiste, implica, e, non |
| `ℕ`, `ℝ`, `(p : ℝ)` | naturali, reali, `p` visto come reale |
| `Real.log`, `Real.logb 2 p` | `ln`, `log₂ p` |
| `Nat.size p` (anche `bit p`) | numero di bit di `p` |
| `⌊X⌋₊` | parte intera di `X` |
| `#s`, `∏ r ∈ s, f r` | numero di elementi di `s`, prodotto su `s` |
| `Psi Y b` | `Ψ(Y, b)` |
| `B n = some q` / `B n = none` | l'algoritmo restituisce `q` / la ricerca è fallita |
| `sorry` | buco: dimostrazione ancora da scrivere |
| `by decide +kernel` | il nucleo di Lean esegue il calcolo e ne controlla l'esito |

---

## 6. Il lavoro di tutti i giorni

Il progetto vive su GitHub. Le novità arrivano così: io lavoro su un **ramo** (una copia
parallela), lo carico e apro una **pull request**, cioè la proposta di unire quel ramo al ramo
principale `main`. Tu la guardi e, se va bene, la unisci.

### Guardare una pull request su GitHub

- **Cosa fai:** apri `github.com/claudiodgr/exact-primes-lean`, scheda *Pull requests*, scegli
  quella aperta. Nella scheda *Files changed* vedi in verde le righe aggiunte e in rosso quelle
  tolte.
- **Cosa ottieni:** il riepilogo di cosa contiene e di come è stata verificata.

### Provarla sul Mac prima di unirla

- **Cosa fai:** nel terminale di VS Code

  ```bash
  git fetch
  git switch m4-termination     # il nome del ramo è scritto nella pull request
  lake build
  ```

- **Cosa ottieni:** i file del ramo nuovo e, dopo `lake build`,
  `Build completed successfully`: il tuo Mac ha verificato anche le dimostrazioni nuove.

### Unirla e riallinearsi

- **Cosa fai:** sulla pagina della pull request premi **Merge pull request**, poi nel terminale

  ```bash
  git switch main
  git pull
  lake build
  ```

- **Cosa ottieni:** `main` aggiornato sul Mac e ricontrollato.

`lake exe cache get` va rifatto solo se cambia la versione di Mathlib; in quel caso è scritto
nella pull request.

---

## 7. Che cosa è verificato e che cosa no

- **Verificato da Lean:** Lemma 1, Lemma 2, Corollario 1, il seme, il controesempio alla
  versione originale dell'ipotesi, la correttezza dell'uscita di `B(n)` e il Teorema 1 nella
  forma "se `H_seed`, allora per ogni `n ≥ 127` l'algoritmo restituisce un primo di esattamente
  `n` bit".
- **Non verificato, e non verificabile così:** `H_seed` stessa. Lean la tratta come ipotesi.
- **Non formalizzato:** i tempi di calcolo (`Õ(n⁵)`), la tabella per `n ≤ 126`, i conteggi di
  candidati e potenze modulari, il §6 del paper.

---

## 8. Se qualcosa non va

| Cosa vedi | Cosa fare |
|---|---|
| `lake: command not found` | chiudi e riapri il Terminale (o VS Code) dopo aver installato elan |
| al passo 4 GitHub non mostra il repository | controlla di aver fatto l'accesso con l'utente `claudiodgr` |
| la compilazione parte da Mathlib e non finisce | `Ctrl+C`, poi `lake exe cache get`, poi `lake build` |
| errori dopo un aggiornamento | `lake exe cache get`, poi `lake build` |
| l'Infoview resta fermo | `Cmd+Shift+P` → `Lean 4: Server: Restart File` |
| un file è rosso e non sai perché | `git restore .` riporta tutto allo stato originale; se resta rosso, copia il messaggio e mandamelo |
