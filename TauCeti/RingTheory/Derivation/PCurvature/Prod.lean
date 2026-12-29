/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Prod
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Prod

/-!
# The `p`-curvature of a direct sum

The covariant derivatives of the direct sum `∇ ⊕ ∇'` of two connections act diagonally
(`TauCeti.ModuleConnection.evalDerivation_prod`), and so do their `p`-th powers. Hence the
`p`-curvature of a direct sum is diagonal, `ψ_{∇ ⊕ ∇'}(D) = ψ_∇(D) × ψ_{∇'}(D)`, and it vanishes
exactly when both `p`-curvatures vanish.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, §5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  (c : ModuleConnection (KaehlerDifferential.D R A) M)
  (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]

/-- The `p`-curvature of a direct sum of connections is diagonal: along every derivation it is
the product of the `p`-curvatures of the summands. -/
@[simp]
theorem pCurvature_prod (D : Derivation R A A) :
    (c.prod c').pCurvature p D = (c.pCurvature p D).prodMap (c'.pCurvature p D) := by
  ext <;> simp

/-- The `p`-curvature of a direct sum along a derivation vanishes exactly when the
`p`-curvatures of both summands vanish along it. -/
@[simp↓]
theorem pCurvature_prod_eq_zero_iff (D : Derivation R A A) :
    (c.prod c').pCurvature p D = 0 ↔ c.pCurvature p D = 0 ∧ c'.pCurvature p D = 0 := by
  simp

end TauCeti.ModuleConnection
