/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
import ExactPrimes.Paper

/-!
# Demonstration file

This file is not part of the formalization. It is a scratch file for running the algorithm and
inspecting the statements. Place the cursor on a line starting with `#` and read the result in
the Lean Infoview panel.

* `#eval expression` computes a value;
* `#check name` displays the statement of a theorem.
-/

open ExactPrimes

-- The algorithm of the paper. `some q` means "returned `q`".
#eval B 2
#eval B 64
#eval B 128
#eval B 200

-- Bit length of the result (`Nat.size` is the number of bits).
#eval (B 200).map Nat.size

-- The certificate for n = 128: the list of triples (p, k, a), from the seed upwards.
#eval Bcert 128

-- Does the verifier accept the certificate?
#eval (Bcert 128).map (fun x => verifyCert 128 x.1 x.2)

-- Length of the chain for n = 256 (Table 3 of the paper: 32 + 1 steps).
#eval (Bcert 256).map (fun x => x.2.length)

-- Counts of Table 3: candidates examined.
#eval candidates 128
#eval candidates 256

-- Test (2.2) on the example of Section 5: base 2 does not suffice, base 3 does.
#eval cert22 430089224920139 832 2
#eval cert22 430089224920139 832 3

-- The statements of the paper, as stated in Lean.
#check @Paper.lemma1
#check @Paper.lemma2
#check @Paper.corollary1_part1
#check @Paper.theorem1
