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

Let `R` be a ring with involution in which `2` is invertible, with a unit `t` such that
`star t = -t`, and let `A` be a topological `R`-module with a continuous compatible involution on
which the elements of `R` act continuously. The coordinates `(h, k) ↦ h + t • k` of
`TauCeti.selfAdjointProdAddEquiv` form a homeomorphism.

## Main definitions

* `TauCeti.selfAdjointProdContinuousAddEquiv`: the additive homeomorphism `(h, k) ↦ h + t • k`.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] [AddCommGroup A]
  [StarAddMonoid A] [Module R A] [StarModule R A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousStar A] [ContinuousConstSMul R A] {t : Rˣ}

/-- The **self-adjoint coordinates along a skew-adjoint unit** `t`, `(h, k) ↦ h + t • k`, as an
additive homeomorphism. -/
def selfAdjointProdContinuousAddEquiv (ht : (t : R) ∈ skewAdjoint R) :
    selfAdjoint A × selfAdjoint A ≃ₜ+ A where
  __ := selfAdjointProdAddEquiv R ht
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_fst).add
      ((continuous_subtypeVal.comp continuous_snd).const_smul (t : R))).congr
        fun x ↦ (selfAdjointProdAddEquiv_apply R ht x).symm
  continuous_invFun :=
    ((continuous_hermitianPart R).prodMk
      ((continuous_hermitianPart R).comp (continuous_const_smul ((t⁻¹ : Rˣ) : R)))).congr
        fun x ↦ (selfAdjointProdAddEquiv_symm_apply R ht x).symm

/-- The element with self-adjoint coordinates `(h, k)` is `h + t • k`. -/
@[simp]
theorem selfAdjointProdContinuousAddEquiv_apply (ht : (t : R) ∈ skewAdjoint R)
    (x : selfAdjoint A × selfAdjoint A) :
    selfAdjointProdContinuousAddEquiv R ht x = (x.1 : A) + (t : R) • (x.2 : A) :=
  selfAdjointProdAddEquiv_apply R ht x

/-- The self-adjoint coordinates of `x` are the hermitian parts of `x` and of `t⁻¹ • x`. -/
@[simp]
theorem selfAdjointProdContinuousAddEquiv_symm_apply (ht : (t : R) ∈ skewAdjoint R) (x : A) :
    (selfAdjointProdContinuousAddEquiv R ht).symm x =
      (hermitianPart R x, hermitianPart R (((t⁻¹ : Rˣ) : R) • x)) :=
  selfAdjointProdAddEquiv_symm_apply R ht x

end TauCeti
