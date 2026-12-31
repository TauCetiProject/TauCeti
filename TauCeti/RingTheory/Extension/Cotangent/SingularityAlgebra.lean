/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.RingTheory.Extension.Cotangent.Dual.Algebra
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The singularity algebra of a syntomic algebra

Let `S` be an algebra over a commutative ring `R`, and let `L` be the naive cotangent complex of `S`
over `R`, which is `I/I² → S ⊗[P] Ω[P⁄R]` for a formally smooth presentation `P → S` with kernel
`I`. The *singularity algebra* of `S` over `R` is the symmetric algebra of the `S`-module `H¹(L^∨)`.
Its spectrum is the relative singularity scheme of `Spec S` over `Spec R`.

Suppose that `S` is syntomic over `R` or, more generally, that `S` admits a formally smooth
presentation over `R` such that `I/I²` is finite projective
(`TauCeti.Algebra.HasFiniteProjectiveConormal`). Then the points of the singularity algebra in an
`S`-algebra `A` are the elements of `H⁻¹(A ⊗ L)`, naturally in `A`. If `T` is a smooth `S`-algebra,
the singularity algebra of `T` over `R` is the base change to `T` of that of `S`. On points, this is
the canonical map from `H⁻¹(A ⊗ L)` for `S` to `H⁻¹(A ⊗ L)` for `T`. If `S` is formally smooth over
`R`, its singularity algebra is `S`.

Here `H⁻¹(A ⊗ L)` is the kernel of `A ⊗ I/I² → A ⊗ (S ⊗[P] Ω[P⁄R])`
(`Algebra.Extension.coeffH1Cotangent`), for any formally smooth presentation. No comparison with the
derived tensor product with the full cotangent complex is made in this file.

## Main definitions

* `TauCeti.Algebra.SingularityAlgebra R S`: the singularity algebra.
* `TauCeti.Algebra.SingularityAlgebra.pointsEquiv`: its functor of points.
* `TauCeti.Algebra.SingularityAlgebra.baseChangeEquiv`: its base change along a smooth map.

## Main results

* `TauCeti.Algebra.SingularityAlgebra.coe_pointsEquiv_comp`: the points are natural in the algebra.
* `TauCeti.Algebra.SingularityAlgebra.pointsEquiv_liftEquiv_comp_baseChangeEquiv_symm`: base change
  along a smooth map is compatible with the description of the points.
* `TauCeti.Algebra.SingularityAlgebra.baseChangeEquiv_trans`: the base change isomorphisms are
  transitive in towers.
* `TauCeti.Algebra.SingularityAlgebra.algebraMap_bijective_of_formallySmooth`: the singularity
  algebra of a formally smooth algebra `S` is `S`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.6](https://arxiv.org/abs/2102.13459)
* D. Arinkin, D. Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
  conjecture*, Selecta Math. 21 (2015), Section 2.3
-/

public section

noncomputable section

open Module TensorProduct Algebra

universe v v' u w w'

namespace TauCeti.Algebra

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The **singularity algebra** of `S` over `R`: the symmetric algebra of the first cohomology of
the dual of the naive cotangent complex. -/
abbrev SingularityAlgebra : Type _ :=
  SymmetricAlgebra S (H1DualCotangentComplex R S)

/-- If `S` is formally smooth over `R`, then its singularity algebra is `S`. -/
theorem SingularityAlgebra.algebraMap_bijective_of_formallySmooth [FormallySmooth R S] :
    Function.Bijective (algebraMap S (SingularityAlgebra R S)) :=
  SymmetricAlgebra.algebraMap_bijective_of_subsingleton S _

open Algebra.Extension

namespace SingularityAlgebra

variable {R : Type u} {S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [hS : HasFiniteProjectiveConormal.{v} R S]

section Points

variable (P : Extension.{w} R S) [FormallySmooth R P.Ring] (A : Type*) [CommRing A] [Algebra S A]

/-- **The functor of points of the singularity algebra.** If `S` has finite projective conormal
module over `R`, then the points of its singularity algebra in an `S`-algebra `A` are the elements
of `H⁻¹(A ⊗ L)`, computed by any formally smooth presentation. -/
def pointsEquiv : (SingularityAlgebra R S →ₐ[S] A) ≃ P.coeffH1Cotangent A A :=
  SymmetricAlgebra.lift.symm.trans (P.coeffH1CotangentEquivHom A A).symm.toEquiv

/-- The bijection `pointsEquiv` does not depend on the universe in
`TauCeti.Algebra.HasFiniteProjectiveConormal`. -/
theorem pointsEquiv_universe_eq [hS' : HasFiniteProjectiveConormal.{v'} R S] :
    pointsEquiv (hS := hS) P A = pointsEquiv (hS := hS') P A := by
  unfold pointsEquiv
  rw [coeffH1CotangentEquivHom_universe_eq (hS := hS) (hS' := hS') A A P]

variable {P A}

/-- The point attached to an element of `H⁻¹(A ⊗ L)`, on the generators. -/
@[simp]
theorem pointsEquiv_symm_apply_ι (x : P.coeffH1Cotangent A A)
    (φ : Algebra.H1DualCotangentComplex R S) :
    (pointsEquiv P A).symm x (SymmetricAlgebra.ι S _ φ) = P.coeffH1CotangentEquivHom A A x φ := by
  simp [pointsEquiv]

/-- The linear map attached to a point is the restriction of the point to the generators. -/
@[simp]
theorem coeffH1CotangentEquivHom_pointsEquiv (f : SingularityAlgebra R S →ₐ[S] A) :
    P.coeffH1CotangentEquivHom A A (pointsEquiv P A f) =
      f.toLinearMap ∘ₗ SymmetricAlgebra.ι S _ := by
  refine LinearMap.ext fun φ ↦ ?_
  rw [← pointsEquiv_symm_apply_ι, Equiv.symm_apply_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

/-- The element of `H⁻¹(A ⊗ L)` attached to a point does not depend on the presentation. -/
@[simp]
theorem map_pointsEquiv {P' : Extension.{w'} R S} [FormallySmooth R P'.Ring] (f : P.Hom P')
    (F : SingularityAlgebra R S →ₐ[S] A) :
    coeffH1Cotangent.map A A f (pointsEquiv P A F) = pointsEquiv P' A F := by
  apply (P'.coeffH1CotangentEquivHom A A).injective
  rw [coeffH1CotangentEquivHom_map, coeffH1CotangentEquivHom_pointsEquiv,
    coeffH1CotangentEquivHom_pointsEquiv]

/-- The elements of `H⁻¹(A ⊗ L)` attached to a point by two formally smooth presentations correspond
under the comparison isomorphism. -/
@[simp]
theorem equivOfFormallySmooth_pointsEquiv {P' : Extension.{w'} R S} [FormallySmooth R P'.Ring]
    (F : SingularityAlgebra R S →ₐ[S] A) :
    coeffH1Cotangent.equivOfFormallySmooth A A P P' (pointsEquiv P A F) = pointsEquiv P' A F := by
  apply (P'.coeffH1CotangentEquivHom A A).injective
  rw [coeffH1CotangentEquivHom_equivOfFormallySmooth, coeffH1CotangentEquivHom_pointsEquiv,
    coeffH1CotangentEquivHom_pointsEquiv]

/-- The points of the singularity algebra are natural in the algebra. -/
@[simp]
theorem coe_pointsEquiv_comp {A' : Type*} [CommRing A'] [Algebra S A'] (g : A →ₐ[S] A')
    (f : SingularityAlgebra R S →ₐ[S] A) :
    (pointsEquiv P A' (g.comp f) : A' ⊗[S] P.Cotangent) =
      g.toLinearMap.rTensor P.Cotangent (pointsEquiv P A f) := by
  -- The map `g` is only linear over `S`, so the coefficients are restricted to `S`.
  have h : coeffH1Cotangent.changeScalars S (pointsEquiv P A' (g.comp f)) =
      coeffH1Cotangent.mapCoeff P g.toLinearMap
        (coeffH1Cotangent.changeScalars S (pointsEquiv P A f)) := by
    apply (P.coeffH1CotangentEquivHom S A').injective
    rw [coeffH1CotangentEquivHom_mapCoeff]
    simp [LinearMap.comp_assoc]
  simpa using congrArg Subtype.val h

end Points

section BaseChange

variable [Algebra R T] [IsScalarTower R S T] [Smooth S T]

variable (R S T) in
/-- **Smooth base change of the singularity algebra.** Let `S` have finite projective conormal
module over `R`. If `T` is smooth over `S`, then the singularity algebra of `T` over `R` is the base
change to `T` of that of `S`. -/
def baseChangeEquiv : T ⊗[S] SingularityAlgebra R S ≃ₐ[T] SingularityAlgebra R T :=
  (SymmetricAlgebra.scalarTensorBialgEquiv (k := S) (K := T)).toAlgEquiv.trans
    (SymmetricAlgebra.mapEquiv T (H1DualCotangentComplex.equivBaseChange R S T).symm)

variable (R S T) in
/-- The isomorphism `baseChangeEquiv` does not depend on the universe in
`TauCeti.Algebra.HasFiniteProjectiveConormal`. -/
theorem baseChangeEquiv_universe_eq [hS' : HasFiniteProjectiveConormal.{v'} R S] :
    baseChangeEquiv (hS := hS) R S T = baseChangeEquiv (hS := hS') R S T := by
  unfold baseChangeEquiv
  rw [H1DualCotangentComplex.equivBaseChange_universe_eq (hS := hS) (hS' := hS') R S T]

/-- On generators, `baseChangeEquiv` is the inverse of
`TauCeti.Algebra.H1DualCotangentComplex.equivBaseChange`. -/
@[simp]
theorem baseChangeEquiv_tmul_ι (t : T) (φ : Algebra.H1DualCotangentComplex R S) :
    baseChangeEquiv R S T (t ⊗ₜ SymmetricAlgebra.ι S _ φ) =
      SymmetricAlgebra.ι T _ ((H1DualCotangentComplex.equivBaseChange R S T).symm (t ⊗ₜ φ)) := by
  simp [baseChangeEquiv]

/-- On generators, the inverse of `baseChangeEquiv` is the map
`TauCeti.Algebra.H1DualCotangentComplex.toBaseChange`. -/
@[simp]
theorem baseChangeEquiv_symm_ι (φ : Algebra.H1DualCotangentComplex R T) :
    (baseChangeEquiv R S T).symm (SymmetricAlgebra.ι T _ φ) =
      (SymmetricAlgebra.ι S _).baseChange T (H1DualCotangentComplex.toBaseChange R S T φ) := by
  have h : (baseChangeEquiv R S T).toLinearMap ∘ₗ (SymmetricAlgebra.ι S _).baseChange T =
      SymmetricAlgebra.ι T _ ∘ₗ (H1DualCotangentComplex.equivBaseChange R S T).symm := by
    ext
    simp
  obtain ⟨x, rfl⟩ := (H1DualCotangentComplex.equivBaseChange R S T).symm.surjective φ
  rw [AlgEquiv.symm_apply_eq, H1DualCotangentComplex.toBaseChange_equivBaseChange_symm]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearMap_apply] using
    (LinearMap.congr_fun h x).symm

/-- For `T = S`, `baseChangeEquiv` is the canonical isomorphism. -/
@[simp]
theorem baseChangeEquiv_self :
    baseChangeEquiv R S S = Algebra.TensorProduct.lid S (SingularityAlgebra R S) := by
  refine AlgEquiv.coe_toAlgHom_injective (Algebra.TensorProduct.ext (by ext) ?_)
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)
  have h : (H1DualCotangentComplex.equivBaseChange R S S).symm (1 ⊗ₜ φ) = φ := by
    rw [← H1DualCotangentComplex.toBaseChange_self,
      H1DualCotangentComplex.equivBaseChange_symm_toBaseChange]
  simp [h]

/-- The isomorphisms `baseChangeEquiv` are transitive for a tower `S → T → U` of smooth maps. -/
theorem baseChangeEquiv_trans (U : Type*) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
    [IsScalarTower R T U] [IsScalarTower S T U] [Smooth T U]
    (x : U ⊗[T] (T ⊗[S] SingularityAlgebra R S)) :
    haveI := HasFiniteProjectiveConormal.of_smooth R S T
    haveI : IsScalarTower R S U := .to₁₂₄ R S T U
    haveI : Smooth S U := .comp S T U
    baseChangeEquiv R T U (Algebra.TensorProduct.map (.id U U) (baseChangeEquiv R S T).toAlgHom x) =
      baseChangeEquiv R S U (Algebra.TensorProduct.cancelBaseChange S T U U _ x) := by
  have := HasFiniteProjectiveConormal.of_smooth R S T
  have : IsScalarTower R S U := .to₁₂₄ R S T U
  have : Smooth S U := .comp S T U
  suffices h : (baseChangeEquiv R T U).toAlgHom.comp
      (Algebra.TensorProduct.map (.id U U) (baseChangeEquiv R S T).toAlgHom) =
        (baseChangeEquiv R S U).toAlgHom.comp
          (Algebra.TensorProduct.cancelBaseChange S T U U _).toAlgHom from DFunLike.congr_fun h x
  refine Algebra.TensorProduct.ext (by ext) (Algebra.TensorProduct.ext (by ext) ?_)
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)
  have h : (H1DualCotangentComplex.equivBaseChange R T U).symm
      (1 ⊗ₜ (H1DualCotangentComplex.equivBaseChange R S T).symm (1 ⊗ₜ φ)) =
        (H1DualCotangentComplex.equivBaseChange R S U).symm (1 ⊗ₜ φ) := by
    rw [LinearEquiv.eq_symm_apply, H1DualCotangentComplex.equivBaseChange_apply,
      H1DualCotangentComplex.toBaseChange_trans (T := T)]
    simp
  simp [h]

omit [IsScalarTower R S T] in
/-- **Smooth base change on points.** Let `T` be smooth over `S`, and let `A` be a `T`-algebra. A
point `F` in `A` of the singularity algebra of `S` extends to a point of that of `T`. The
corresponding elements of `H⁻¹(A ⊗ L)` for `S` and for `T` are related by the map induced by any
homomorphism `f` of formally smooth presentations over `S → T`. -/
theorem pointsEquiv_liftEquiv_comp_baseChangeEquiv_symm {P : Extension.{w} R S}
    {Q : Extension.{w'} R T} [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q)
    {A : Type*} [CommRing A] [Algebra S A] [Algebra T A] [IsScalarTower S T A]
    (F : SingularityAlgebra R S →ₐ[S] A) :
    haveI := f.isScalarTower
    haveI := HasFiniteProjectiveConormal.of_smooth R S T
    pointsEquiv Q A ((AlgHom.liftEquiv S T _ A F).comp (baseChangeEquiv R S T).symm.toAlgHom) =
      coeffH1Cotangent.map A A f (pointsEquiv P A F) := by
  have := f.isScalarTower
  have := HasFiniteProjectiveConormal.of_smooth R S T
  have h : (AlgHom.liftEquiv S T _ A F).toLinearMap ∘ₗ
      (SymmetricAlgebra.ι S (Algebra.H1DualCotangentComplex R S)).baseChange T =
        (F.toLinearMap ∘ₗ SymmetricAlgebra.ι S _).liftBaseChange T := by
    rw [AlgHom.liftEquiv_toLinearMap, LinearMap.liftBaseChange_comp]
  apply (Q.coeffH1CotangentEquivHom A A).injective
  rw [coeffH1CotangentEquivHom_pointsEquiv, coeffH1CotangentEquivHom_map_eq_comp_toBaseChange,
    coeffH1CotangentEquivHom_pointsEquiv, ← h]
  refine LinearMap.ext fun φ ↦ ?_
  simp

end BaseChange

end SingularityAlgebra

end TauCeti.Algebra
