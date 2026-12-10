import ExactPrimes.Main
import ExactPrimes.Examples

/-!
# Controllo degli assiomi

Per ogni risultato si stampa l'elenco degli assiomi usati. Un risultato completo deve dipendere
solo da `propext`, `Classical.choice`, `Quot.sound`; la presenza di `sorryAx` segnalerebbe una
dimostrazione incompleta; `Lean.ofReduceBool` segnalerebbe l'uso di `native_decide`
(che in questo progetto non si usa).
-/

open ExactPrimes

#print axioms prime_of_pocklington
#print axioms exists_witness
#print axioms seed_prime
#print axioms not_HAP
#print axioms q_spec
#print axioms verifyCert_sound
#print axioms Bcert_verifies
#print axioms B_sound
#print axioms two_mul_sq_lt_two_pow
#print axioms B_128
#print axioms q128_spec
#print axioms pow_succ_le_sum
#print axioms simplex_bound_finset
#print axioms simplex_bound
#print axioms threshold_B3
#print axioms threshold_B9
#print axioms exists_link_B3
#print axioms climb_complete
#print axioms landing_complete
#print axioms B_complete
#print axioms main_theorem
