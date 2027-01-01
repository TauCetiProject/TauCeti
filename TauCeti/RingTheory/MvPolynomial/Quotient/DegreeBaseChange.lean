/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap

/-!
# Base change of a homogeneous piece of a polynomial quotient

The tensor comparison for polynomial quotients restricts to every degree. A homogeneous
ideal gives a direct sum decomposition on the quotient, so the inclusion of one piece
remains injective under arbitrary extension of coefficients.
-/

public section

open MvPolynomial TensorProduct TauCeti.GradedAlgebra

namespace MvPolynomial

attribute [local instance] gradedAlgebra

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def homogeneousCoeffMap (n : ℕ) :
    homogeneousSubmodule σ R n →ₗ[R] homogeneousSubmodule σ S n :=
  (mapAlgHom (Algebra.ofId R S)).toLinearMap.restrict
    (p := homogeneousSubmodule σ R n) (q := (homogeneousSubmodule σ S n).restrictScalars R)
    (fun _ h ↦ IsHomogeneous.map h (algebraMap R S))

private theorem coe_homogeneousCoeffMap (n : ℕ) (p : homogeneousSubmodule σ R n) :
    (homogeneousCoeffMap (S := S) n p : MvPolynomial σ S) =
      map (algebraMap R S) (p : MvPolynomial σ R) := by
  refine (LinearMap.coe_restrict_apply (f := (mapAlgHom (Algebra.ofId R S)).toLinearMap)
    (p := homogeneousSubmodule σ R n) (q := (homogeneousSubmodule σ S n).restrictScalars R)
    (fun _ h ↦ IsHomogeneous.map h (algebraMap R S)) p).trans ?_
  rw [AlgHom.toLinearMap_apply, mapAlgHom_apply, Algebra.toRingHom_ofId]

private theorem isBaseChange_homogeneousCoeffMap (n : ℕ) :
    IsBaseChange S (homogeneousCoeffMap (σ := σ) (R := R) (S := S) n) :=
  isBaseChange_component (i := n) (f := TauCeti.MvPolynomial.gradedCoeffMap σ R S)
    (hfR := TauCeti.MvPolynomial.gradedCoeffMap_commutes σ R S)
    (TauCeti.MvPolynomial.isBaseChange_gradedCoeffMap σ R S)
    (homogeneousCoeffMap n) (fun x ↦ (coe_homogeneousCoeffMap (S := S) n x).trans
      (MvPolynomial.gradedCoeffMap_apply σ R S x).symm)

/-- The forms of any degree commute with extension of coefficients. -/
noncomputable def homogeneousSubmoduleBaseChangeEquiv (n : ℕ) :
    (S ⊗[R] homogeneousSubmodule σ R n) ≃ₗ[S] homogeneousSubmodule σ S n :=
  (isBaseChange_homogeneousCoeffMap (σ := σ) (R := R) (S := S) n).equiv

/-- On a pure tensor, coefficient extension multiplies the extended form by its left factor. -/
@[simp]
theorem coe_homogeneousSubmoduleBaseChangeEquiv_tmul (n : ℕ) (s : S)
    (p : homogeneousSubmodule σ R n) :
    ((homogeneousSubmoduleBaseChangeEquiv n (s ⊗ₜ[R] p) : homogeneousSubmodule σ S n) :
      MvPolynomial σ S) = s • map (algebraMap R S) (p : MvPolynomial σ R) := by
  rw [homogeneousSubmoduleBaseChangeEquiv, IsBaseChange.equiv_tmul, Submodule.coe_smul,
    coe_homogeneousCoeffMap]

end MvPolynomial

namespace Ideal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

local notation "extendedIdeal" I => Ideal.map (MvPolynomial.map (algebraMap R S)) I

/-- The degree pieces of a quotient by a homogeneous polynomial ideal commute with extension
of coefficients along every ring map. -/
noncomputable def quotientPieceBaseChangeEquiv {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (n : ℕ) :
    (S ⊗[R] quotientPiece (homogeneousSubmodule σ R) I n) ≃ₗ[S]
      quotientPiece (homogeneousSubmodule σ S) (extendedIdeal I) n := by
  let J : HomogeneousIdeal (homogeneousSubmodule σ R) := ⟨I, hI⟩
  let K : HomogeneousIdeal (homogeneousSubmodule σ S) :=
    ⟨extendedIdeal I, hI.map_mvPolynomialMap (algebraMap R S)⟩
  let f := J.quotientGradingMap K (TauCeti.MvPolynomial.gradedCoeffMap σ R S) (by
    rw [TauCeti.MvPolynomial.toRingHom_gradedCoeffMap]
    exact Ideal.le_comap_map)
  have hf (r : R) : f (algebraMap R (MvPolynomial σ R ⧸ J.toIdeal) r) =
      algebraMap R (MvPolynomial σ S ⧸ K.toIdeal) r := by
    dsimp only [f]
    rw [← Ideal.Quotient.mk_algebraMap, HomogeneousIdeal.quotientGradingMap_mk,
      TauCeti.MvPolynomial.gradedCoeffMap_commutes, Ideal.Quotient.mk_algebraMap]
  let g := Ideal.quotientMapₐ (I := I) K.toIdeal (mapAlgHom (Algebra.ofId R S))
    (by change I ≤ (extendedIdeal I).comap _; exact Ideal.le_comap_map)
  have hg (x : MvPolynomial σ R ⧸ J.toIdeal) : f x = g x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    dsimp only [f, g]
    rw [HomogeneousIdeal.quotientGradingMap_mk, gradedCoeffMap_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply, Algebra.toRingHom_ofId]
  let fₐ : (MvPolynomial σ R ⧸ J.toIdeal) →ₐ[R] MvPolynomial σ S ⧸ K.toIdeal :=
    { toRingHom := f.toRingHom, commutes' := hf }
  have h : IsBaseChange S fₐ.toLinearMap := by
    rw [show fₐ = g from AlgHom.ext hg]
    exact isBaseChange_quotientMap_mapAlgHom I K.toIdeal rfl
  letI : GradedAlgebra J.quotientGrading :=
    gradedAlgebraQuotientPiece (homogeneousSubmodule σ R) J.toIdeal J.isHomogeneous
  letI : GradedAlgebra K.quotientGrading :=
    gradedAlgebraQuotientPiece (homogeneousSubmodule σ S) K.toIdeal K.isHomogeneous
  exact (isBaseChange_component (R := R) (S := S) (𝒜 := J.quotientGrading)
    (ℬ := K.quotientGrading) (i := n) (f := f) (hfR := hf) h
    (g.toLinearMap.restrict (p := J.quotientGrading n)
      (q := (K.quotientGrading n).restrictScalars R) (fun x hx ↦ hg x ▸ f.map_mem hx))
    (fun x ↦ (hg x).symm)).equiv

/-- Included into the full quotient, the comparison is the ambient tensor comparison. -/
@[simp]
theorem coe_quotientPieceBaseChangeEquiv_apply {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (n : ℕ)
    (x : S ⊗[R] quotientPiece (homogeneousSubmodule σ R) I n) :
    ((quotientPieceBaseChangeEquiv hI n x :
        quotientPiece (homogeneousSubmodule σ S) (extendedIdeal I) n) :
      MvPolynomial σ S ⧸ extendedIdeal I) =
      I.tensorQuotientMvPolynomialEquiv
        ((quotientPiece (homogeneousSubmodule σ R) I n).subtype.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul s p =>
    let g : (MvPolynomial σ R ⧸ I) →ₐ[R] MvPolynomial σ S ⧸ extendedIdeal I :=
      Ideal.quotientMapₐ (I := I) (extendedIdeal I) (mapAlgHom (Algebra.ofId R S))
        (by change I ≤ (extendedIdeal I).comap _; exact Ideal.le_comap_map)
    rw [LinearMap.baseChange_tmul]
    change s • g (p : MvPolynomial σ R ⧸ I) =
      I.tensorQuotientMvPolynomialEquiv (s ⊗ₜ[R] (p : MvPolynomial σ R ⧸ I))
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (p : MvPolynomial σ R ⧸ I)
    dsimp only [g]
    rw [← hq, tensorQuotientMvPolynomialEquiv_tmul, Ideal.quotient_map_mkₐ,
      Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply, Algebra.toRingHom_ofId]

end Ideal
