module

import all ExactPrimes.Pocklington
import all ExactPrimes.Seed
import all ExactPrimes.Algorithm
import all ExactPrimes.SmallTableData
import all ExactPrimes.SmallTable
import all ExactPrimes.SmoothCount
import all ExactPrimes.Thresholds
import all ExactPrimes.Bounds
import all ExactPrimes.Soundness
import all ExactPrimes.Hypothesis
import all ExactPrimes.Completeness
import all ExactPrimes.Main
import all ExactPrimes.Counts
import all ExactPrimes.Examples
import all ExactPrimes.Paper
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Controllo degli assiomi

Due controlli.

1. **Automatico, su tutto il progetto.** Il comando qui sotto passa in rassegna *ogni*
   dichiarazione dei file `ExactPrimes/*.lean` e fa fallire la compilazione se una sola di esse
   usa un assioma diverso dai tre standard di Lean (`propext`, `Classical.choice`, `Quot.sound`).
   In particolare fallirebbe con `sorryAx` (dimostrazione incompleta) e con gli assiomi che
   `native_decide` aggiunge a ogni uso (in questo progetto `native_decide` non si usa).

   I file sono importati con `import all`: così il controllo vede anche le dichiarazioni private
   e i lemmi ausiliari, non solo quelle pubbliche.

2. **A vista, sugli enunciati del paper.** Per ogni enunciato di `Paper.lean` si stampa l'elenco
   degli assiomi, così chi apre il file lo legge con i propri occhi.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    if (`ExactPrimes).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        count := count + 1
        for a in ← collectAxioms c do
          unless allowed.contains a do
            throwError "{c} usa l'assioma non standard {a}"
  logInfo m!"Controllate {count} dichiarazioni del progetto: usano solo propext, Classical.choice, Quot.sound."

open ExactPrimes

/-! ### §2 -/
#print axioms Paper.lemma1
#print axioms Paper.lemma1_integer
#print axioms Paper.remark1
#print axioms Paper.lemma2
#print axioms Paper.remark2a
#print axioms Paper.remark2b
#print axioms Paper.corollary1_part1
#print axioms Paper.corollary1_part2

/-! ### §3 -/
#print axioms Paper.seed_facts
#print axioms Paper.seed_chain
#print axioms Paper.seed_chain_certified
#print axioms Paper.hypothesis1_iff
#print axioms Paper.remark3
#print axioms Paper.table_facts

/-! ### §4 -/
#print axioms Paper.theorem1
#print axioms Paper.theorem1_certificate
#print axioms Paper.theorem1_verification
#print axioms Paper.theorem1_certificate_length
#print axioms Paper.theorem1_counts
#print axioms Paper.theorem1_candidates_lt
#print axioms Paper.eq_4_1
#print axioms Paper.eq_4_2
#print axioms Paper.eq_4_3

/-! ### §5 -/
#print axioms Paper.section5_values
#print axioms Paper.table3_128
#print axioms Paper.section5_all_lengths
#print axioms Paper.section5_certificates
#print axioms Paper.section5_base3
