import ExactPrimes.Main
import ExactPrimes.Examples

/-!
# Controllo degli assiomi

Per ogni risultato si stampa l'elenco degli assiomi usati. Un risultato completo deve dipendere
solo da `propext`, `Classical.choice`, `Quot.sound`; la presenza di `sorryAx` segnala una
dimostrazione ancora da completare; `Lean.ofReduceBool` segnalerebbe l'uso di `native_decide`
(che in questo progetto non si usa).
-/

open ExactPrimes

#print axioms prime_of_pocklington
#print axioms exists_witness
#print axioms seed_prime
#print axioms not_HAP
#print axioms B_sound
#print axioms two_mul_sq_lt_two_pow
#print axioms B_128
#print axioms q128_spec
#print axioms pow_succ_le_sum
#print axioms simplex_bound_finset
#print axioms simplex_bound
#print axioms threshold_B3
#print axioms threshold_B9
#print axioms main_theorem
