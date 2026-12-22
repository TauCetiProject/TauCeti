/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Graded.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing

/-!
# The λ-ring structure on the completion of the symmetric functions

Let `A` be a commutative ring with a pre-λ structure `Λ`. The pre-λ structure
`TauCeti.PreLambdaStructure.symmetricFunction Λ` on the ring `Λ_A` of symmetric functions over `A`
extends to its completion `Λ̂_A`, the formal sums `g = Σₙ gₙ` of symmetric functions `gₙ` of
degree `n`. The reason is that the λ-operations of `Λ_A` are local in the degree
(`TauCeti.PreLambdaStructure.isDegreeLocal_symmetricFunction`): the component of degree `d` of
`λᵏ f` only depends on the components of `f` of degree at most `d`.

So the component of degree `d` of `λᵏ g`, for `g` in `Λ̂_A`, is the component of degree `d` of
`λᵏ (g₀ + ⋯ + g_d)` in `Λ_A`. This is the construction
`TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion` for the grading of `Λ_A` by degree,
which applies to every graded ring whose λ-operations are local in the degree. It is the unique
pre-λ structure on `Λ̂_A` for which the inclusion of `Λ_A` is a morphism
(`TauCeti.PreLambdaStructure.IsDegreeLocal.toGradedCompletionHom`) and in which the component of
degree `d` of `λᵏ g` only depends on the components of `g` of degree at most `d`
(`TauCeti.PreLambdaStructure.IsDegreeLocal.eq_gradedCompletion`). It is special exactly when `Λ`
is.

With this structure, the plethysm `f[g]` (`TauCeti.SymmetricFunction.plethysm`) is defined for
every symmetric function `f` over `A` and every `g` in `Λ̂_A`.

## Main definitions

* `TauCeti.PreLambdaStructure.completedSymmetricFunction Λ`: the pre-λ structure on `Λ̂_A`.

## Main results

* `TauCeti.PreLambdaStructure.isSpecial_completedSymmetricFunction_iff`: the structure on `Λ̂_A`
  is special exactly when `Λ` is.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Section 2, for the
  completion of the ring of symmetric functions.
* S. Garoufalidis and E. Getzler, *Graph complexes and the symplectic character of the Torelli
  group*, Appendix A.3, for the completion of the ring of symmetric functions as a λ-ring.
* This instance of the construction was first formalized, over `ℤ`, in
  [Tau Ceti PR #59279](https://github.com/TauCetiProject/TauCeti/pull/59279).
-/

public noncomputable section

namespace TauCeti

namespace PreLambdaStructure

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)

/-- **The pre-λ structure on the completion of the symmetric functions** over a pre-λ ring `A`: the
component of degree `d` of `λᵏ g` is that of `λᵏ (g₀ + ⋯ + g_d)`, for the pre-λ structure
`TauCeti.PreLambdaStructure.symmetricFunction Λ` on `Λ_A`. -/
abbrev completedSymmetricFunction : PreLambdaStructure (CompletedSymmetricFunction A) :=
  (isDegreeLocal_symmetricFunction Λ).gradedCompletion

/-- **The pre-λ structure on the completion of the symmetric functions is special** exactly when
the structure on the coefficients `A` is. -/
theorem isSpecial_completedSymmetricFunction_iff :
    (completedSymmetricFunction Λ).IsSpecial ↔ Λ.IsSpecial :=
  (isDegreeLocal_symmetricFunction Λ).isSpecial_gradedCompletion_iff.trans
    isSpecial_symmetricFunction_iff

end PreLambdaStructure

end TauCeti
