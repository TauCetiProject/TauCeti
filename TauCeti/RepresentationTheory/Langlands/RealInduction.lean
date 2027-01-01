/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.RealModulus
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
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

open TauCeti TauCeti.Cocharacter WithConv BialgHom Derivation Representation

namespace TauCeti.Langlands.RealInduction

section

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  (l : A →ₐc[R] LaurentPolynomial R)

/-- The represented dynamic parabolic of a cocharacter. -/
abbrev parabolicGroup :=
  CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R A) (parabolicDefiningHopfIdeal l)

/-- The represented dynamic Levi of a cocharacter. -/
abbrev leviGroup :=
  CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R A) (leviDefiningHopfIdeal l)

/-- The Levi is closed in the parabolic, so its cotangent space is a quotient
of that of the parabolic. -/
theorem finite_cotangentSpace_leviGroup
    [Module.Finite R (Bialgebra.CotangentSpace R (parabolicGroup l))] :
    Module.Finite R (Bialgebra.CotangentSpace R (leviGroup l)) :=
  Module.Finite.of_surjective _
    (Bialgebra.cotangentSpaceMap_surjective (CommHopfAlgCat.quotientMapOfLe_surjective
      (_root_.CommHopfAlgCat.of R A) (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)))

end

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

theorem normalizedAction_apply (p : WithConv (parabolicGroup l →ₐ[ℝ] ℝ)) (v : V) :
    normalizedAction l σ p v = ((φ).realHalfModulus p : ℂ) • σ (mapDomain φ p) v := by
  rw [normalizedAction, charTwist_apply_apply, MonoidHom.comp_apply]

end

attribute [local instance] adjointComodule

private def unipotentEquiv :
    ↥(φ).dualCotangentIntertwiner.ker.toSubmodule ≃ₗ[ℝ] unipotentLieIdeal (B := ℝ) l :=
  (LinearEquiv.ofEq _ _ (by
    rw [IntertwiningMap.ker_toSubmodule, toLinearMap_dualCotangentIntertwiner])).trans
      l.parabolicLimitKerEquivUnipotentLieIdeal

private theorem coe_unipotentEquiv_apply (x : (φ).dualCotangentIntertwiner.ker.toSubmodule) :
    (unipotentEquiv l x).val =
      HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l) (cotangentLinearEquiv x.val) := by
  rw [unipotentEquiv, LinearEquiv.trans_apply,
    coe_parabolicLimitKerEquivUnipotentLieIdeal_apply]
  rfl

/-- The adjoint action on the Lie algebra of the dynamic unipotent subgroup. -/
def unipotentAdjoint : Representation ℝ (WithConv (parabolicGroup l →ₐ[ℝ] ℝ))
    (unipotentLieIdeal (B := ℝ) l) :=
  (unipotentEquiv l).conjRingEquiv.toMonoidHom.comp
    (φ).dualCotangentIntertwiner.ker.toRepresentation

/-- In the Lie algebra of the parabolic this is the actual adjoint action. -/
theorem coe_unipotentAdjoint_apply (p : WithConv (parabolicGroup l →ₐ[ℝ] ℝ))
    (v : unipotentLieIdeal (B := ℝ) l) :
    (unipotentAdjoint l p v).val =
      HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l)
        (adjointRepresentation ℝ (parabolicGroup l) ℝ p
          ((HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l)).symm v.val)) := by
  obtain ⟨x, rfl⟩ := (unipotentEquiv l).surjective v
  change (unipotentEquiv l ((φ).dualCotangentIntertwiner.ker.toRepresentation p
    ((unipotentEquiv l).symm (unipotentEquiv l x)))).val = _
  rw [LinearEquiv.symm_apply_apply, coe_unipotentEquiv_apply, coe_unipotentEquiv_apply,
    LieEquiv.symm_apply_apply]
  exact congrArg _ (cotangentLinearEquiv_basePointsRepresentation p x.val)

/-- The normalizing factor is the positive square root of the absolute determinant on
the Lie algebra of the kernel of the dynamic Levi projection. -/
theorem realHalfModulus_eq_sqrt_det (p : WithConv (parabolicGroup l →ₐ[ℝ] ℝ)) :
    ((φ).realHalfModulus p : ℂ) =
      Real.sqrt |LinearMap.det (unipotentAdjoint l p)| := by
  rw [coe_realHalfModulus_apply]
  congr 3
  exact (LinearMap.det_conj _ (unipotentEquiv l)).symm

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
      (Real.sqrt |LinearMap.det (unipotentAdjoint l p)| : ℂ) •
        σ (mapDomain φ p) (kFiniteContMDiffCoind.value f x) := by
  rw [kFiniteContMDiffCoind.value_mul_left, normalizedAction_apply, realHalfModulus_eq_sqrt_det]

end TauCeti.Langlands.RealInduction
