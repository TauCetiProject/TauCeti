/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.TwistedDual
public import TauCeti.RepresentationTheory.KLR.Symmetries.Grading

/-!
# The duality `⊛` on graded quiver Hecke modules

For a graded module `M` over the quiver Hecke algebra `Rₙ`, finite over `k`, the module
`M^⊛ = ⨁_d Hom_k(M_(-d), k)` with `(a • f)(m) = f(ω(a) • m)`, where `ω` is the anti-involution
fixing the generators, is the twisted graded dual
`TauCeti.GradedModuleCat.twistedDual (reverseOpEquiv P n) _ M` of
`TauCeti.Algebra.Category.GradedModuleCat.TwistedDual`; `ω` has degree zero
(`TauCeti.KLR.QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece`) for all parameters.

Since `ω` fixes every sequence idempotent `e(𝐢)`, over a field the graded dimension of `e(𝐢)M^⊛`
is that of `e(𝐢)M` with `q` replaced by `q⁻¹`
(`TauCeti.KLR.QuiverHeckeAlgebra.smulGradedDimension_e_twistedDual`): the character of `M^⊛` is
the bar conjugate of the character of `M`; this is the input for choosing the self-dual shift of
each graded simple module.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, for the duality `⊛` and its effect on characters.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite LaurentPolynomial TauCeti.GradedModuleCat

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- **Characters of `⊛`-duals.** Over a field, the graded dimension of `e(𝐢)M^⊛` is that of
`e(𝐢)M` with `q` replaced by `q⁻¹`, where `M^⊛` is the dual twisted by the anti-involution `ω`
fixing the generators. -/
theorem smulGradedDimension_e_twistedDual (M : GradedModuleCat (gradedPiece P n))
    [Module.Finite k M] (i : Fin n → I) :
    (twistedDual (reverseOpEquiv P n) (fun _ _ ↦ unop_reverseOpEquiv_mem_gradedPiece)
        M).smulGradedDimension (e i) =
      invert (M.smulGradedDimension (e i)) :=
  smulGradedDimension_twistedDual _ _ M (e_mem_gradedPiece P i) (by simp)

end TauCeti.KLR.QuiverHeckeAlgebra
