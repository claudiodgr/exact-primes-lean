# Guida passo per passo: il progetto sul tuo Mac

Scopo: far ricontrollare al tuo Mac tutte le dimostrazioni e imparare a guardarle in VS Code.
Non serve saper scrivere Lean.

Ogni passo dice **cosa fai** e **cosa ottieni**. Se ciò che ottieni è diverso, vai alla
sezione 8.

L'idea in tre righe:

- il paper di Roberto contiene enunciati (lemmi, teorema) e dimostrazioni scritte a parole;
- qui gli stessi enunciati sono scritti in Lean, e le dimostrazioni sono scritte in modo che un
  programma (il "nucleo" di Lean) possa controllarle passaggio per passaggio;
- "compilare" il progetto vuol dire far fare quel controllo al tuo computer.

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

Il repository è pubblico: per scaricarlo non serve accedere a GitHub.

- **Cosa fai:**
  1. apri VS Code;
  2. `Cmd+Shift+P`, scrivi `Git: Clone`, Invio;
  3. incolla questo indirizzo e premi Invio:

     ```
     https://github.com/claudiodgr/exact-primes-lean.git
     ```

  4. scegli la cartella dove metterlo (per esempio *Documenti*);
  5. alla domanda finale scegli **Open**.
- **Cosa ottieni:** VS Code aperto sulla cartella `exact-primes-lean`, con l'elenco dei file a
  sinistra (`ExactPrimes`, `Esperimenti.lean`, `README.md`, `TUTORIAL.md`, …).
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

- **Cosa ottieni:** dopo qualche minuto (la tabella dei 125 primi da sola ne richiede circa
  uno), una serie di righe. Tre cose da guardare:

  1. la riga

     ```
     Controllate … dichiarazioni del progetto: usano solo propext, Classical.choice, Quot.sound.
     ```

     (al posto dei puntini c'è un numero, circa 590);
  2. una riga per ogni enunciato del paper, per esempio

     ```
     'ExactPrimes.Paper.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```

  3. l'ultima riga: `Build completed successfully`.

  Le righe gialle che dicono `consider adding module` sono avvisi innocui: ignorale.
- **Che cosa significa:** il nucleo di Lean, sul tuo computer, ha riletto e accettato ogni
  passaggio di ogni dimostrazione. È una verifica indipendente da quella fatta sul cloud.
  "Solo `propext`, `Classical.choice`, `Quot.sound`" vuol dire: non c'è nessuna dimostrazione
  lasciata a metà e nessuna scorciatoia.

Due cose da **non** fare:

- non lanciare `lake update`: cambierebbe la versione di Mathlib fissata dal progetto;
- se VS Code mostra "Building Mathlib…" con migliaia di file, sta ricompilando Mathlib da zero
  (ore): chiudi VS Code, rifai il passo 5 dal Terminale e riapri.

---

## 2. Guardare una dimostrazione in VS Code

- **Cosa fai:** nell'elenco a sinistra apri `ExactPrimes/Paper.lean`.
- **Cosa ottieni:** a destra compare il pannello **Lean Infoview**. Se non c'è:
  `Cmd+Shift+P`, scrivi `Lean 4: Infoview: Toggle Infoview`, Invio. La prima apertura di un
  file richiede da qualche secondo a un minuto.

Come leggere i segnali:

| Segnale | Significato |
|---|---|
| barra arancione sul margine sinistro | Lean sta ancora controllando quelle righe: aspetta |
| nessuna sottolineatura, barra sparita | il file è verificato |
| sottolineatura gialla | avviso; su un teorema con `sorry` vorrebbe dire "dimostrazione mancante" |
| sottolineatura rossa | errore: quella dimostrazione non è accettata |

Tre gesti utili:

- **cursore su una riga di una dimostrazione:** l'Infoview mostra le ipotesi disponibili e,
  dopo il simbolo `⊢`, ciò che resta da dimostrare in quel punto;
- **mouse sopra un nome:** compare il suo enunciato;
- **`Cmd+clic` su un nome:** salti a dove è definito (anche dentro Mathlib); per tornare
  indietro `Ctrl+-`.

---

## 3. Giro guidato (20 minuti)

### Prima tappa: gli enunciati del paper

**`ExactPrimes/Paper.lean` è il file più importante.** Contiene gli enunciati del paper, uno
per uno, con lo stesso numero: `lemma1`, `remark1`, `lemma2`, `remark2a`, `remark2b`,
`corollary1_part1`, `corollary1_part2`, `hypothesis1_iff`, `remark3`, `theorem1`, `eq_4_1`,
`eq_4_2`, `eq_4_3`, …

- **Cosa fai:** tieni aperto il PDF del paper accanto a VS Code e confronta, per esempio, il
  Lemma 2 del PDF con `theorem lemma2` nel file. Sopra ogni enunciato c'è la traduzione in
  italiano.
- **Cosa ottieni:** la conferma, con i tuoi occhi, che Lean sta dimostrando proprio quello che
  il paper afferma. È l'unica cosa che Lean non può controllare da solo (vedi sezione 5).

In questo file le dimostrazioni sono cortissime, perché rimandano agli altri file: lì c'è il
lavoro vero.

### Seconda tappa: il cruscotto

**`ExactPrimes/Audit.lean`.** Metti il cursore sulla riga `run_cmd do`.

- **Cosa ottieni:** nell'Infoview, `Controllate … dichiarazioni del progetto: usano solo
  propext, Classical.choice, Quot.sound`. Più sotto, cursore su `#print axioms Paper.theorem1`:
  ottieni l'elenco degli assiomi del Teorema 1. Sono i tre assiomi standard di Lean. Se nel
  progetto ci fosse un buco, qui comparirebbe `sorryAx` e la compilazione fallirebbe.

### Terza tappa: fare esperimenti

**`Esperimenti.lean`** (nella cartella principale) è un file libero, fatto apposta per provare.

- **Cosa fai:** aprilo e metti il cursore sulle righe che cominciano con `#eval`.
- **Cosa ottieni**, riga per riga:

  | Riga | Risultato nell'Infoview |
  |---|---|
  | `#eval B 64` | `some 9223372646902029691`, il `q(64)` del paper |
  | `#eval B 128` | `some 170141426337963142862402703992910670807`, il `q(128)` del paper |
  | `#eval (B 200).map Nat.size` | `some 200`: il risultato ha proprio 200 bit |
  | `#eval Bcert 128` | il primo e la sua catena di terne `(p, k, a)`: il certificato |
  | `#eval (Bcert 256).map (fun x => x.2.length)` | `some 33`: i "32 + 1" gradini della Tabella 3 |
  | `#eval candidates 128` | `372`: i candidati della Tabella 3 |
  | `#eval cert22 430089224920139 832 2` | `false`: con la base 2 il test non passa |
  | `#eval cert22 430089224920139 832 3` | `true`: con la base 3 sì |

- **Prova tu:** cambia `200` in un altro numero, per esempio `#eval B 300`. Con numeri grandi
  (sopra 1000) ci vogliono parecchi secondi.

### Quarta tappa: i file con le dimostrazioni

Segui l'ordine: è lo stesso del paper.

1. **`Pocklington.lean` — Lemma 2.** Leggi l'enunciato di `prime_of_pocklington` (le righe
   prima di `:= by`), poi clicca su righe diverse della dimostrazione e guarda l'Infoview
   cambiare.
2. **`SmoothCount.lean` e `Thresholds.lean` — Lemma 1 e Corollario 1.** In `Thresholds.lean`
   guarda `threshold_B3` e `threshold_B9`: sono le soglie `m ≥ 45` e `n ≥ 127`.
3. **`Seed.lean` — il seme.** `seedChain` è la catena del §3.1; `seed_prime` dice che `p₀` è
   primo. *Prova:* cambia un `24` in `25` dentro `seedChain`. *Ottieni:* `seedChain_end` si
   sottolinea di rosso, perché la catena non arriva più a `p₀`. Annulla con `Cmd+Z`.
4. **`Hypothesis.lean` — l'ipotesi.** `HSeed` è l'ipotesi del paper (resta un'ipotesi);
   `not_HAP` è il teorema "la versione senza soglia era falsa" con `p = 5`, `X = 331`.
5. **`Algorithm.lean` e `SmallTable.lean` — l'algoritmo `B(n)`.** In `Algorithm.lean` ci sono
   la salita (`climb`, fase 1) e l'atterraggio (`landing`, fase 2), usati per `n ≥ 127`. In
   `SmallTable.lean` c'è la tabella per `2 ≤ n ≤ 126` (i numeri veri stanno in
   `SmallTableData.lean`) e, in fondo, la definizione di `B`: "se `n ≤ 126` leggi la tabella,
   altrimenti sali e atterra".
6. **`Soundness.lean` — il verificatore.** `verifyCert` è il programma che controlla un
   certificato; `verifyCert_sound` dice che, se lo accetta, il numero è davvero un primo di
   esattamente `n` bit, senza usare `H_seed`.
7. **`Completeness.lean` — i passi 1–4 del Teorema 1.**
   - `exists_link_B3`: un gradino della salita esiste sempre (Passo 2);
   - `climb_complete`: la salita arriva in fondo e cade nella finestra giusta (Passo 3);
   - `landing_complete`: l'atterraggio trova un primo di `n` bit (Passo 4);
   - `B_complete`: quindi `B(n)` restituisce sempre qualcosa.

   Nota la prima ipotesi di tutti e quattro: `(h : HSeed)`. È il modo in cui Lean scrive
   "supponendo `H_seed`".
8. **`Counts.lean` — il passo 5: i conteggi.** `candidates_lt` (meno di `n³` candidati) e
   `modPowers_le` (al più `3n³ + 9n²` potenze modulari).
9. **`Main.lean` — il Teorema 1.** `main_theorem` mette insieme tutto.

---

## 4. Cosa puoi toccare senza paura

Tutto: le modifiche restano sul tuo Mac finché non le carichi tu.

- **Per provare:** usa `Esperimenti.lean`; aggiungi righe `#eval …` o `#check nome` (mostra
  l'enunciato di `nome`).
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
theorem nome (ipotesi…) : tesi := dimostrazione
```

La parte da controllare con i propri occhi è `(ipotesi…) : tesi`. Lean garantisce che la
dimostrazione dimostra *quell'enunciato*; che l'enunciato dica ciò che dice il paper lo deve
controllare una persona. Per questo esiste `Paper.lean`.

Esempio, il teorema finale:

```lean
theorem theorem1 (h : HSeed) {n : ℕ} (hn : 2 ≤ n) :
    ∃ q, B n = some q ∧ q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n
```

Si legge: *supponendo `H_seed`* (`h : HSeed`), *per ogni naturale `n`* (`{n : ℕ}`) *con
`n ≥ 2`* (`hn : 2 ≤ n`), *esiste `q` tale che* (`∃ q,`) *l'algoritmo restituisce `q`*
(`B n = some q`) *e* (`∧`) *`q` è primo e `2^(n-1) ≤ q < 2^n`*.

| In Lean | Significa |
|---|---|
| `(hp : p.Prime)` | ipotesi, di nome `hp`: `p` è primo |
| `(h : HSeed)` | ipotesi: vale `H_seed` |
| `(_hodd : Odd p)` | ipotesi presente nell'enunciato ma non usata nella dimostrazione (il trattino basso davanti al nome) |
| `a ^ (2 * k * p) ≡ 1 [MOD N]` | `a^(2kp) ≡ 1 (mod N)` |
| `Nat.gcd x N = 1` | `gcd(x, N) = 1` |
| `∀`, `∃`, `→`, `↔`, `∧`, `¬` | per ogni, esiste, implica, se e solo se, e, non |
| `ℕ`, `ℝ`, `(p : ℝ)` | naturali, reali, `p` visto come reale |
| `Real.log`, `Real.logb 2 p` | `ln`, `log₂ p` |
| `Nat.size p` (anche `bit p`) | numero di bit di `p` |
| `⌊X⌋₊`, `⌈X⌉₊` | parte intera inferiore e superiore di `X` |
| `s.card`, `∏ r ∈ s, f r`, `∑ m ∈ s, f m` | numero di elementi di `s`, prodotto e somma su `s` |
| `Nat.primesBelow (b + 1)` | l'insieme dei primi `≤ b` |
| `Psi Y b` | `Ψ(Y, b)` |
| `B n = some q` / `B n = none` | l'algoritmo restituisce `q` / la ricerca è fallita |
| `sorry` | buco: dimostrazione ancora da scrivere (nel progetto non ce ne sono) |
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
- **Cosa ottieni:** il riepilogo di cosa contiene e di come è stata verificata. In fondo alla
  pagina c'è l'esito del controllo automatico: GitHub ricompila tutto da solo a ogni modifica
  (ci mette qualche minuto). Segno verde: tutte le dimostrazioni passano. Croce rossa: qualcosa
  non compila, ed è meglio non unire.

### Provarla sul Mac prima di unirla

- **Cosa fai:** nel terminale di VS Code

  ```bash
  git fetch
  git switch m5-paper-statements     # il nome del ramo è scritto nella pull request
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

- **Verificato da Lean** (l'elenco completo, con i nomi, è nella tabella del `README.md`):
  Lemma 1, Remark 1, Lemma 2, Remark 2, Corollario 1, il seme e la sua catena, il Remark 3, la
  tabella per `2 ≤ n ≤ 126`, il Teorema 1 nella forma "se `H_seed`, allora per ogni `n ≥ 2`
  l'algoritmo restituisce un primo di esattamente `n` bit con il suo certificato", la verifica
  dei certificati senza usare `H_seed`, i conteggi (meno di `n³` candidati, al più `3n³ + 9n²` potenze
  modulari), la lunghezza del certificato (al più `n - 48` anelli), le equazioni (4.1)–(4.3), i
  valori `q(64)` e `q(128)`, e tutte le lunghezze da 2 a 140 senza bisogno di `H_seed`.
- **Non verificato, e non verificabile così:** `H_seed` stessa. Lean la tratta come ipotesi,
  esattamente come fa il paper.
- **Non formalizzato:** i tempi di calcolo in operazioni sui bit (`O(n⁴ M(n))`, `Õ(n⁵)`), i
  numeri sperimentali (tempi, percentuali, censimenti), la Tabella 1, il §6 del paper.

---

## 8. Se qualcosa non va

| Cosa vedi | Cosa fare |
|---|---|
| `lake: command not found` | chiudi e riapri il Terminale (o VS Code) dopo aver installato elan |
| al passo 4 VS Code chiede di accedere a GitHub | per scaricare non serve: incolla l'indirizzo completo indicato al passo 4 |
| la compilazione parte da Mathlib e non finisce | `Ctrl+C`, poi `lake exe cache get`, poi `lake build` |
| errori dopo un aggiornamento | `lake exe cache get`, poi `lake build` |
| `lake build` sembra fermo su `SmallTable` | è normale: sta ricontrollando i 125 primi della tabella; aspetta un paio di minuti |
| l'Infoview resta fermo | `Cmd+Shift+P` → `Lean 4: Server: Restart File` |
| un file è rosso e non sai perché | `git restore .` riporta tutto allo stato originale; se resta rosso, copia il messaggio e mandamelo |
