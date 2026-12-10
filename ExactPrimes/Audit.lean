/-
Copyright (c) 2026 Claudio Di Grazia and Roberto Pillitteri.
Released under the MIT license as described in the file LICENSE.
-/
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
# Axiom audit

Two checks are performed.

1. **Automatic, over the whole project.** The command below goes through *every* declaration of
   the files `ExactPrimes/*.lean` and makes the build fail if any of them depends on an axiom
   other than the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).
   In particular it fails on `sorryAx` (an incomplete proof) and on the axioms that
   `native_decide` introduces at each use (`native_decide` is not used in this project).

   The files are imported with `import all`, so that the check also covers private declarations
   and auxiliary lemmas, not only the public ones.

2. **By inspection, on the statements of the paper.** For each statement of `Paper.lean` the
   list of axioms is printed, so that it can be read directly in the build output.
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
            throwError "{c} depends on the non-standard axiom {a}"
  logInfo m!"Axiom audit: {count} declarations checked, all depending only on \
    propext, Classical.choice, Quot.sound."

open ExactPrimes

/-! ### Section 2 -/
#print axioms Paper.psi_def
#print axioms Paper.lemma1
#print axioms Paper.lemma1_integer
#print axioms Paper.remark1
#print axioms Paper.lemma2
#print axioms Paper.remark2a
#print axioms Paper.remark2b
#print axioms Paper.corollary1_part1
#print axioms Paper.corollary1_part2

/-! ### Section 3 -/
#print axioms Paper.seed_facts
#print axioms Paper.seed_chain
#print axioms Paper.seed_chain_certified
#print axioms Paper.hypothesis1_iff
#print axioms Paper.remark3
#print axioms Paper.table_facts

/-! ### Section 4 -/
#print axioms Paper.theorem1
#print axioms Paper.theorem1_certificate
#print axioms Paper.theorem1_verification
#print axioms Paper.theorem1_certificate_length
#print axioms Paper.theorem1_counts
#print axioms Paper.theorem1_candidates_lt
#print axioms Paper.eq_4_1
#print axioms Paper.eq_4_2
#print axioms Paper.eq_4_3

/-! ### Section 5 -/
#print axioms Paper.section5_values
#print axioms Paper.table3_128
#print axioms Paper.section5_all_lengths
#print axioms Paper.section5_certificates
#print axioms Paper.section5_base3
