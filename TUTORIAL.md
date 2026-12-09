# Guida: vedere e controllare il progetto sul Mac

Questa guida serve a ricompilare il progetto sul tuo computer e a leggere le dimostrazioni in
VS Code. Non serve saper scrivere Lean: basta saper aprire i file e leggere gli enunciati.

## 1. Cosa serve sul Mac

| Cosa | Come controllare (nel Terminale) | Se manca |
|---|---|---|
| VS Code con l'estensione "Lean 4" | già installati | — |
| `elan` (gestore delle versioni di Lean) | `elan --version` | `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \| sh`, poi chiudi e riapri il Terminale |
| `git` | `git --version` | macOS propone da solo di installare gli strumenti da riga di comando: accetta |
| Spazio su disco | — | servono circa 11 GB (3 per Lean, 7,5 per Mathlib precompilata) |

Non devi installare a mano né Lean né Mathlib: la versione giusta di Lean (4.36.0) si scarica da
sola al primo comando `lake`, perché è scritta nel file `lean-toolchain` del progetto.

## 2. Procurarsi il progetto

**Da GitHub** (quando il repository esiste):

```bash
cd ~/Documents            # o la cartella che preferisci
git clone https://github.com/claudiodgr/exact-primes-lean.git
cd exact-primes-lean
```

**Dallo zip** (per guardare subito): decomprimi `exact-primes-lean.zip` e, nel Terminale,
entra nella cartella con `cd`.

## 3. Prima compilazione

Dentro la cartella del progetto:

```bash
lake exe cache get        # scarica Mathlib già compilata: qualche minuto, una volta sola
lake build                # compila il progetto: 1–3 minuti
```

Alla fine deve comparire `Build completed successfully`. Prima di quella riga `lake build`
stampa, per ogni teorema, gli assiomi da cui dipende (vedi il punto 5).

Due avvertenze:

* **Non lanciare `lake update`**: cambierebbe la versione di Mathlib fissata dal progetto.
* **Fai `lake exe cache get` prima di aprire la cartella in VS Code.** Se VS Code mostra
  "Building Mathlib…" con migliaia di file, sta ricompilando Mathlib da zero (ore): chiudilo,
  lancia `lake exe cache get` e riapri.

## 4. Aprire il progetto in VS Code

1. *File → Open Folder…* e scegli la cartella `exact-primes-lean` (proprio quella che contiene
   `lakefile.toml`, non una sottocartella).
2. Apri un file, per esempio `ExactPrimes/Pocklington.lean`.
3. A destra compare il pannello **Lean Infoview**. Se non c'è: `Cmd+Shift+P`, scrivi
   "Lean 4: Infoview: Toggle Infoview", Invio.

Come leggere ciò che vedi:

* barra arancione sul margine sinistro: Lean sta ancora controllando quelle righe;
* nessuna sottolineatura rossa quando la barra sparisce: il file è verificato;
* sottolineatura gialla: avviso; su un teorema con `sorry` significa "dimostrazione mancante";
* sottolineatura rossa: errore, la dimostrazione non è accettata.

Se il pannello resta bloccato: `Cmd+Shift+P` → "Lean 4: Server: Restart File".

## 5. Giro guidato (dieci minuti)

1. **`ExactPrimes/Audit.lean`** — il cruscotto. Metti il cursore su una riga `#print axioms …`:
   l'Infoview mostra gli assiomi usati da quel teorema. `[propext, Classical.choice,
   Quot.sound]` vuol dire dimostrazione completa; se compare `sorryAx`, da qualche parte c'è
   ancora un buco.
2. **`ExactPrimes/Pocklington.lean`** — il Lemma 2. Leggi l'enunciato di
   `prime_of_pocklington`, poi clicca su righe diverse della dimostrazione: nell'Infoview vedi
   le ipotesi disponibili e, dopo `⊢`, ciò che resta da dimostrare in quel punto.
3. **`ExactPrimes/Seed.lean`** — la catena del seme. In `seedChain` cambia un numero (per
   esempio un `24` in `25`): `seedChain_end` diventa rosso, perché la catena non arriva più a
   `p₀`. Annulla con `Cmd+Z`.
4. **`ExactPrimes/Algorithm.lean`** — l'algoritmo. In fondo al file, prima di
   `end ExactPrimes`, aggiungi la riga `#eval B 128`: nell'Infoview compare il primo di 128 bit
   del paper. Prova anche `#eval (Bcert 256).map (fun x => x.2.length)` (numero di anelli).
   Poi cancella le righe.
5. **`ExactPrimes/Hypothesis.lean`** — `HSeed` è l'ipotesi del paper; `not_HAP` è il teorema
   "la versione originale era falsa" (`p = 5`, `X = 331`).
6. **`ExactPrimes/SmoothCount.lean`** e **`Thresholds.lean`** — Lemma 1 e Corollario 1.
7. **`ExactPrimes/Main.lean`** — il Teorema 1. Qui c'è l'unico `sorry` rimasto
   (`B_complete`).

Altre due comodità: passando il mouse su un nome compare il suo enunciato; con `Cmd+clic` si
salta alla definizione, anche dentro Mathlib.

## 6. Leggere un enunciato Lean

Un teorema ha la forma `theorem nome (ipotesi…) : tesi := by dimostrazione`. La parte che una
persona deve controllare è `(ipotesi…) : tesi`: Lean garantisce che la dimostrazione dimostra
quell'enunciato, non che l'enunciato sia quello del paper.

| In Lean | Significa |
|---|---|
| `(hp : p.Prime)` | ipotesi, di nome `hp`: `p` è primo |
| `a ^ (2 * k * p) ≡ 1 [MOD N]` | `a^(2kp) ≡ 1 (mod N)` |
| `Nat.gcd x N = 1` | `gcd(x, N) = 1` |
| `∀`, `∃`, `→`, `∧`, `¬` | per ogni, esiste, implica, e, non |
| `ℕ`, `ℝ`, `(p : ℝ)` | naturali, reali, `p` visto come reale |
| `Real.log`, `Real.logb 2 p` | `ln`, `log₂ p` |
| `⌊X⌋₊` | parte intera di `X` |
| `#s`, `∏ r ∈ s, f r` | numero di elementi di `s`, prodotto su `s` |
| `Psi Y b` | `Ψ(Y, b)` |
| `B n = some q` / `B n = none` | l'algoritmo restituisce `q` / la ricerca è fallita |
| `sorry` | buco: dimostrazione ancora da scrivere |
| `by decide +kernel` | il nucleo di Lean esegue il calcolo e ne controlla l'esito |

## 7. Aggiornarsi

Quando sul repository arrivano novità:

```bash
git pull
lake build
```

`lake exe cache get` va rifatto solo se cambia la versione di Mathlib (in quel caso lo trovi
scritto nel messaggio della modifica).

## 8. Se qualcosa non va

* `lake: command not found` — chiudi e riapri il Terminale dopo aver installato elan.
* La compilazione parte da Mathlib e non finisce più — interrompi con `Ctrl+C` e lancia
  `lake exe cache get`.
* Errori dopo un aggiornamento — `lake exe cache get`, poi `lake build`.
* Dubbi su un errore rosso — copia il messaggio dell'Infoview e mandamelo.
