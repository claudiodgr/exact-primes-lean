import ExactPrimes.Paper

/-!
# File per fare esperimenti

Questo file non fa parte delle dimostrazioni: serve solo a provare. Puoi cambiare, aggiungere e
cancellare righe quanto vuoi. Metti il cursore su una riga che comincia con `#` e guarda il
risultato nel pannello Lean Infoview a destra.

* `#eval espressione` calcola un valore;
* `#check nome` mostra l'enunciato di un teorema.
-/

open ExactPrimes

-- L'algoritmo del paper. `some q` vuol dire "ha restituito q".
#eval B 2
#eval B 64
#eval B 128
#eval B 200

-- Quanti bit ha il risultato? (`Nat.size` conta i bit.)
#eval (B 200).map Nat.size

-- Il certificato per n = 128: l'elenco delle terne (p, k, a), dal seme in su.
#eval Bcert 128

-- Il verificatore accetta il certificato?
#eval (Bcert 128).map (fun x => verifyCert 128 x.1 x.2)

-- Lunghezza della catena per n = 256 (Tabella 3 del paper: 32 + 1 gradini).
#eval (Bcert 256).map (fun x => x.2.length)

-- Conteggi della Tabella 3: candidati esaminati.
#eval candidates 128
#eval candidates 256

-- Il test (2.2) sull'esempio del §5: la base 2 non basta, la base 3 sì.
#eval cert22 430089224920139 832 2
#eval cert22 430089224920139 832 3

-- Gli enunciati del paper, così come li vede Lean.
#check @Paper.lemma1
#check @Paper.lemma2
#check @Paper.corollary1_part1
#check @Paper.theorem1
