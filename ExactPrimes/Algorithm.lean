module

public import ExactPrimes.Seed

/-!
# Algoritmo `B(n)` (§3.3 del paper), come funzione Lean eseguibile

Trascrizione fedele dei passi 2–4 dell'algoritmo per `n ≥ 127`:

* `D n = 2 n² (n² + 1)`, `L n = ⌈2^(n-2) / D n⌉`;
* fase 1 (`climb`): finché `p < L`, con `m = bit p` si provano `k = 1, …, m²` con le basi
  `{2, 3, 5}` e si passa al primo `N = 2kp + 1` certificato;
* fase 2 (`landing`): `k_min = ⌈2^(n-2) / p⌉`, `k_max = min (⌊(2^(n-1) - 1) / p⌋) (k_min + m²)`,
  basi `{2, …, 23}`.

Le ricerche sono limitate, quindi la funzione è totale e restituisce `none` se una ricerca
fallisce: l'ipotesi `H_seed` serve esattamente a escludere questo caso.
-/

@[expose] public section

namespace ExactPrimes

/-- Le tre basi della fase di salita. -/
def B3 : List ℕ := [2, 3, 5]

/-- Le nove basi della fase di atterraggio (tutti i primi `≤ 23`). -/
def B9 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Numero di bit: `bit p = ⌊log₂ p⌋ + 1`. -/
abbrev bit (p : ℕ) : ℕ := Nat.size p

/-- Prima base della lista che certifica il candidato `2kp + 1`, cioè che supera il test (2.2).
Come nel paper, l'algoritmo non controlla `2k < p`: che valga sempre è dimostrato a parte. -/
def findBase (bases : List ℕ) (p k : ℕ) : Option ℕ :=
  bases.find? (fun a => cert22 p k a)

/-- Scansione di `c` moltiplicatori consecutivi a partire da `lo`, in ordine crescente:
restituisce il primo `(k, a)` certificato. -/
def scan (bases : List ℕ) (p : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0 => none
  | lo, c + 1 =>
    match findBase bases p lo with
    | some a => some (lo, a)
    | none => scan bases p (lo + 1) c

/-- `D = 2 n² (n² + 1)`. -/
def D (n : ℕ) : ℕ := 2 * n ^ 2 * (n ^ 2 + 1)

/-- `L = ⌈2^(n-2) / D⌉`. -/
def L (n : ℕ) : ℕ := (2 ^ (n - 2) + D n - 1) / D n

/-- Fase 1. Il primo argomento è un limite al numero di gradini (ne bastano `n`, perché ogni
gradino aumenta di almeno un bit). Restituisce l'ultimo primo e la catena di terne `(p, k, a)`. -/
def climb (Lb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ))
  | 0, _, _ => none
  | fuel + 1, p, acc =>
    if Lb ≤ p then some (p, acc.reverse)
    else
      match scan B3 p 1 (bit p ^ 2) with
      | some (k, a) => climb Lb fuel (2 * k * p + 1) ((p, k, a) :: acc)
      | none => none

/-- Fase 2: atterraggio esatto su `n` bit a partire da `p`. -/
def landing (n p : ℕ) : Option (ℕ × ℕ) :=
  let kmin := (2 ^ (n - 2) + p - 1) / p
  let kmax := min ((2 ^ (n - 1) - 1) / p) (kmin + bit p ^ 2)
  scan B9 p kmin (kmax + 1 - kmin)

/-- Uscita completa di `B(n)` per `n ≥ 127`: il primo `q` e il certificato (la catena di terne
`(p, k, a)`, atterraggio incluso). -/
def Bcert (n : ℕ) : Option (ℕ × List (ℕ × ℕ × ℕ)) :=
  match climb (L n) n seed [] with
  | none => none
  | some (p, chain) =>
    match landing n p with
    | none => none
    | some (k, a) => some (2 * k * p + 1, chain ++ [(p, k, a)])

/-- Il primo restituito dai passi 2–4 (regime `n ≥ 127`). L'algoritmo completo `B`, con la
tabella per `2 ≤ n ≤ 126`, è definito in `SmallTable.lean`. -/
def Blarge (n : ℕ) : Option ℕ := (Bcert n).map Prod.fst

end ExactPrimes
