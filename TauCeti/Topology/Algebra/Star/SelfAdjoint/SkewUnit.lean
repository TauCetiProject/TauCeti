/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Star
public import TauCeti.Algebra.Star.SelfAdjoint.SkewUnit
import TauCeti.Topology.Algebra.Star.SelfAdjoint

/-!
# Self-adjoint coordinates along a skew-adjoint unit, with topology

Let `E` be a ring with involution and `t` a unit of `E` with `star t = -t`. Let `A` be a topological
`E`-module with a continuous compatible involution, on which some semiring `S` containing `1 / 2`
also acts, each scalar of `E` and of `S` acting continuously. The coordinates `(h, k) ↦ h + t • k`
of `TauCeti.selfAdjointProdAddEquiv` form a homeomorphism.

## Main definitions

* `TauCeti.selfAdjointProdContinuousAddEquiv`: the additive homeomorphism `(h, k) ↦ h + t • k`.
-/

public section

namespace TauCeti

variable (S : Type*) {E A : Type*} [Semiring S] [Invertible (2 : S)] [Ring E] [StarRing E]
  [AddCommGroup A] [StarAddMonoid A] [Module S A] [Module E A] [StarModule E A] [TopologicalSpace A]
  [ContinuousAdd A] [ContinuousStar A] [ContinuousConstSMul S A] [ContinuousConstSMul E A] {t : Eˣ}

/-- The **self-adjoint coordinates along a skew-adjoint unit** `t`, `(h, k) ↦ h + t • k`, as an
additive homeomorphism. -/
def selfAdjointProdContinuousAddEquiv (ht : (t : E) ∈ skewAdjoint E) :
    selfAdjoint A × selfAdjoint A ≃ₜ+ A where
  __ := selfAdjointProdAddEquiv S ht
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_fst).add
      ((continuous_subtypeVal.comp continuous_snd).const_smul (t : E))).congr
        fun x ↦ (selfAdjointProdAddEquiv_apply S ht x).symm
  continuous_invFun :=
    ((continuous_selfAdjointPartAddHom S).prodMk
      ((continuous_selfAdjointPartAddHom S).comp (continuous_const_smul ((t⁻¹ : Eˣ) : E)))).congr
        fun x ↦ (selfAdjointProdAddEquiv_symm_apply S ht x).symm

/-- The element with self-adjoint coordinates `(h, k)` is `h + t • k`. -/
@[simp]
theorem selfAdjointProdContinuousAddEquiv_apply (ht : (t : E) ∈ skewAdjoint E)
    (x : selfAdjoint A × selfAdjoint A) :
    selfAdjointProdContinuousAddEquiv S ht x = (x.1 : A) + (t : E) • (x.2 : A) :=
  selfAdjointProdAddEquiv_apply S ht x

/-- The self-adjoint coordinates of `x` are the self-adjoint parts of `x` and of `t⁻¹ • x`. -/
@[simp]
theorem selfAdjointProdContinuousAddEquiv_symm_apply (ht : (t : E) ∈ skewAdjoint E) (x : A) :
    (selfAdjointProdContinuousAddEquiv S ht).symm x =
      (selfAdjointPartAddHom S x, selfAdjointPartAddHom S (((t⁻¹ : Eˣ) : E) • x)) :=
  selfAdjointProdAddEquiv_symm_apply S ht x

end TauCeti
