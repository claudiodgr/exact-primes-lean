import Mathlib
import ExactPrimes.Soundness

/-!
# Esempi verificati dal kernel

Il kernel di Lean riesegue per intero la ricerca di `B(128)` (372 candidati, 11 anelli) e
conferma il valore `q(128)` riportato nel §5 del paper. Nessun `native_decide`.
-/

namespace ExactPrimes

set_option maxRecDepth 100000 in
/-- `B(128)` restituisce esattamente il primo `q(128)` del paper. -/
theorem B_128 : B 128 = some 170141426337963142862402703992910670807 := by decide +kernel

/-- `q(128)` è un primo di esattamente 128 bit. -/
theorem q128_spec : Nat.Prime 170141426337963142862402703992910670807 ∧
    2 ^ 127 ≤ 170141426337963142862402703992910670807 ∧
    170141426337963142862402703992910670807 < 2 ^ 128 :=
  B_sound (by norm_num) B_128

end ExactPrimes
