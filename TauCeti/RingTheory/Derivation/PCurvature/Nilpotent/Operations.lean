/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Hom
public import TauCeti.RingTheory.Derivation.PCurvature.Nilpotent
public import TauCeti.RingTheory.Derivation.PCurvature.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.LocallyNilpotent.Hom
import TauCeti.LinearAlgebra.End.LocallyNilpotent.Neg
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Nilpotence bounds for tensor products, Hom and dual connections

For connections of nilpotence exponents at most `m` and `n`, the tensor product and Hom
connections have exponent at most `m + n - 1` (N. M. Katz, *Nilpotent connections and the
monodromy theorem*, 1970, Proposition 5.7). The two actions on separate factors commute,
so the bounds on products of `p`-curvature operators require no flatness.

For a finite projective module, duality preserves and reflects each exponent bound.
More precisely, the common kernel of the dual words of length `m` is the annihilator of
the `m`-th step of the original `p`-curvature filtration.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}
  {c' : ModuleConnection (KaehlerDifferential.D R A) N} {p m n : ℕ} [ExpChar A p]

/-- The tensor product has nilpotent `p`-curvature of exponent at most `m + n - 1`. -/
theorem IsNilpotentPCurvature.tensor (hc : c.IsNilpotentPCurvature p m)
    (hc' : c'.IsNilpotentPCurvature p n) :
    (c.tensor c').IsNilpotentPCurvature p (m + n - 1) := by
  rw [isNilpotentPCurvature_def, funext (pCurvature_tensor c c' p)]
  exact Module.End.wordKer_rTensor_add_lTensor_eq_top
    ((c.isNilpotentPCurvature_def p m).mp hc) ((c'.isNilpotentPCurvature_def p n).mp hc')

variable [Module.Projective A M] [Module.Finite A M]

/-- The Hom connection has nilpotent `p`-curvature of exponent at most `m + n - 1`. -/
theorem IsNilpotentPCurvature.hom (hc : c.IsNilpotentPCurvature p m)
    (hc' : c'.IsNilpotentPCurvature p n) :
    (c.hom c').IsNilpotentPCurvature p (m + n - 1) := by
  rw [isNilpotentPCurvature_def, funext (pCurvature_hom c c' p)]
  exact Module.End.wordKer_llcomp_sub_lcomp_eq_top
    ((c.isNilpotentPCurvature_def p m).mp hc) ((c'.isNilpotentPCurvature_def p n).mp hc')

variable (c p)

/-- The dual words kill precisely the functionals vanishing on the corresponding step of
the `p`-curvature filtration. -/
theorem wordKer_pCurvature_dual (m : ℕ) :
    Module.End.wordKer (c.dual.pCurvature p) m = (c.pCurvatureFiltration p m).dualAnnihilator := by
  rw [funext (pCurvature_dual c p), Module.End.wordKer_neg, Module.End.wordKer_dualMap,
    pCurvatureFiltration_def]

/-- Duality preserves and reflects nilpotence of `p`-curvature at every exponent. -/
@[simp]
theorem isNilpotentPCurvature_dual_iff (m : ℕ) :
    c.dual.IsNilpotentPCurvature p m ↔ c.IsNilpotentPCurvature p m := by
  rw [isNilpotentPCurvature_def, wordKer_pCurvature_dual, Submodule.dualAnnihilator_eq_top_iff,
    pCurvatureFiltration_eq_bot_iff]

end TauCeti.ModuleConnection
