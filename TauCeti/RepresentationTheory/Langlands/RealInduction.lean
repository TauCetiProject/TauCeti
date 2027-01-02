/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.RealModulus
public import TauCeti.RepresentationTheory.Coinduced.KFinite

/-!
# Normalized induction from a real Levi

A real cocharacter determines a parabolic with a projection to its Levi.
Pull a representation of the Levi back along this projection and twist by
the positive square root of the absolute determinant of the adjoint action
on the Lie algebra of the dynamic unipotent subgroup, the kernel of the
projection. For a connected reductive group this subgroup is the unipotent
radical of the parabolic. The left covariance law uses the positive half
power for the right translation action.
-/

public section

noncomputable section

open TauCeti TauCeti.Cocharacter WithConv Representation

namespace BialgHom

attribute [local instance] finite_cotangentSpace_leviGroup

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (l : A →ₐc[ℝ] LaurentPolynomial ℝ)
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ (parabolicGroup l))]

local notation "φ" => _root_.CommHopfAlgCat.Hom.hom (parabolicLimitToLeviCoordinateMap l)

section

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]
  (σ : Representation ℂ (WithConv (leviGroup l →ₐ[ℝ] ℝ)) V)

/-- Pull back the inducing representation and twist by the positive half modulus. -/
def normalizedAction : Representation ℂ (WithConv (parabolicGroup l →ₐ[ℝ] ℝ)) V :=
  charTwist (φ).realHalfModulus (σ.comp (mapDomain φ))

/-- The normalized action as a character twist of the inflated representation. -/
theorem normalizedAction_def :
    l.normalizedAction σ = charTwist (φ).realHalfModulus (σ.comp (mapDomain φ)) :=
  (rfl)

@[simp]
theorem normalizedAction_apply (p : WithConv (parabolicGroup l →ₐ[ℝ] ℝ)) (v : V) :
    normalizedAction l σ p v = ((φ).realHalfModulus p : ℂ) • σ (mapDomain φ p) v := by
  rw [normalizedAction, charTwist_apply_apply, MonoidHom.comp_apply]

end

/-- Left covariance in normalized induction already holds on all coinduced functions. -/
theorem coindV_val_mul_left_normalizedAction {G W : Type*} [Monoid G] [AddCommMonoid W]
    [Module ℂ W] {e : WithConv (l.parabolicGroup →ₐ[ℝ] ℝ) →* G}
    {σ : Representation ℂ (WithConv (l.leviGroup →ₐ[ℝ] ℝ)) W}
    (f : coindV e (l.normalizedAction σ)) (p : WithConv (l.parabolicGroup →ₐ[ℝ] ℝ)) (x : G) :
    f.val (e p * x) = (Real.sqrt |LinearMap.det (l.unipotentAdjoint ℝ p)| : ℂ) •
      σ (mapDomain φ p) (f.val x) := by
  rw [mem_coindV.mp f.property, normalizedAction_apply, realHalfModulus_eq_sqrt_abs_det]

open Manifold
open scoped Manifold ContDiff

variable {E F G K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} [Monoid G] [TopologicalSpace G] [ChartedSpace F G]
  [ContMDiffMul I ∞ G] [Monoid K] {κ : K →* G}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]
  {e : WithConv (parabolicGroup l →ₐ[ℝ] ℝ) →* G}
  {σ : Representation ℂ (WithConv (leviGroup l →ₐ[ℝ] ℝ)) W}

/-- The left covariance law in normalized induction, written on actual functions. -/
theorem value_mul_left_normalizedAction
    (f : (kFiniteContMDiffCoind I e (normalizedAction l σ) κ).toSubmodule)
    (p : WithConv (parabolicGroup l →ₐ[ℝ] ℝ)) (x : G) :
    kFiniteContMDiffCoind.value f (e p * x) =
      (Real.sqrt |LinearMap.det (l.unipotentAdjoint ℝ p)| : ℂ) •
        σ (mapDomain φ p) (kFiniteContMDiffCoind.value f x) := by
  rw [kFiniteContMDiffCoind.value_apply, kFiniteContMDiffCoind.value_apply]
  exact l.coindV_val_mul_left_normalizedAction f.val.val p x

end BialgHom
