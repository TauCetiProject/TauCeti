/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Graded.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing

/-!
# The λ-ring structure on the completion of the symmetric functions over `ℤ`

The special λ-ring structure `TauCeti.PreLambdaStructure.symmetricFunction` on the ring `Λ` of
symmetric functions over `ℤ` extends to its completion `Λ̂`, the formal sums `g = Σₙ gₙ` of
symmetric functions `gₙ` of degree `n`. The reason is that the λ-operations of `Λ` are local in
the degree (`TauCeti.PreLambdaStructure.isDegreeLocal_symmetricFunction`): the component of degree
`d` of `λᵏ f` only depends on the components of `f` of degree at most `d`.

So the component of degree `d` of `λᵏ g`, for `g` in `Λ̂`, is the component of degree `d` of
`λᵏ (g₀ + ⋯ + g_d)` in `Λ`. This is the construction
`TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion` for the grading of `Λ` by degree,
which applies to every graded ring with λ-operations local in the degree. It is the unique pre-λ
structure on `Λ̂` for which the inclusion of `Λ` is a morphism
(`TauCeti.PreLambdaStructure.IsDegreeLocal.toGradedCompletionHom`) and in which the component of
degree `d` of `λᵏ g` only depends on the components of `g` of degree at most `d`
(`TauCeti.PreLambdaStructure.IsDegreeLocal.eq_gradedCompletion`). It is special, since `Λ` is.

With this λ-ring structure, the plethysm `f[g]` is defined for every symmetric function `f` in `Λ`
and every `g` in `Λ̂`. The plethystic exponential `Ω[g] = Σₙ hₙ[g]` is an infinite sum of such
plethysms, whose intended domain is the ideal of the `g` with zero component of degree `0`.

## Main definitions

* `TauCeti.PreLambdaStructure.completedSymmetricFunction`: the pre-λ structure on `Λ̂` over `ℤ`.

## Main results

* `TauCeti.PreLambdaStructure.isSpecial_completedSymmetricFunction`: the structure is special.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Sections 2 and 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), for plethysm with formal power series.
* S. Garoufalidis and E. Getzler, *Graph complexes and the symplectic character of the Torelli
  group*, Appendix A.3, for the completion of the ring of symmetric functions as a λ-ring.
-/

public noncomputable section

namespace TauCeti

namespace PreLambdaStructure

/-- **The pre-λ structure on the completion of the symmetric functions over `ℤ`**: the component
of degree `d` of `λᵏ g` is that of `λᵏ (g₀ + ⋯ + g_d)`, for the pre-λ structure on `Λ` computed in
finite alphabets. -/
abbrev completedSymmetricFunction : PreLambdaStructure (CompletedSymmetricFunction ℤ) :=
  isDegreeLocal_symmetricFunction.gradedCompletion

/-- **The pre-λ structure on the completion of the symmetric functions over `ℤ` is special.** -/
theorem isSpecial_completedSymmetricFunction : completedSymmetricFunction.IsSpecial :=
  isDegreeLocal_symmetricFunction.isSpecial_gradedCompletion isSpecial_symmetricFunction

end PreLambdaStructure

end TauCeti
