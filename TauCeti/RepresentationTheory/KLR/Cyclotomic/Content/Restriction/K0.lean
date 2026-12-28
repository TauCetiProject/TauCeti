/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Pairing
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restriction.Projective
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite

/-!
# Cyclotomic restriction on classes of graded projectives

Graded cyclotomic restriction `M ↦ e(β,ν)M` is exact, commutes with the grading shifts and
preserves finitely generated graded projectives. It therefore induces a `ℤ[q,q⁻¹]`-linear map

```text
K₀^gr(proj R^Λ(β + ν)) → K₀^gr(proj R^Λ(β)),   [M] ↦ [e(β,ν)M].
```

For `ν = αᵢ`, multiplying by `qᵢ^(1 - ⟨hᵢ, Λ - β⟩)` gives the action of the normalized functor
`Eᵢ`. It goes in the opposite direction to the action of `Fᵢ` by induction,
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionK0`. Both restriction maps on classes
are defined over every commutative ring and for all parameters, with finitely many colours.

Over a field and for homogeneous parameters, `⟨[P], [N]⟩ = gdim Hom(P, N)` is a pairing of
projective classes, the graded Cartan map being applied to the second one. Restriction is right
adjoint to induction for this pairing, and `⟨Fᵢ x, y⟩ = qᵢ^(⟨hᵢ, Λ - β⟩ - 1) ⟨x, Eᵢ y⟩`. The
pairing of a projective class with a fixed finite-dimensional module is treated in
`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Pairing`.

## Main definitions

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionK0`: graded restriction on classes
  of finite graded projectives.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionK0`: the action of `Eᵢ`.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEuler_gradedInductionK0`:
  induction and restriction are adjoint on projective classes.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEuler_gradedInductionK0_single`:
  the adjunction formula for `Fᵢ` and `Eᵢ` on projective classes.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Corollary 4.6 and §6.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂

section K0

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)

/-- Graded cyclotomic restriction sends finite graded projectives to finite graded
projectives. -/
theorem gradedFiniteProjectiveModules_gradedRestriction_obj
    {M : GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))}
    (hM : gradedFiniteProjectiveModules _ M) :
    gradedFiniteProjectiveModules (contentGradedPiece P Λ (n := β.degree) β)
      ((gradedRestriction P Λ β ν).obj M) := by
  obtain ⟨_, _⟩ := gradedFiniteProjectiveModules_iff.1 hM
  exact gradedFiniteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩

/-- The functor `Eᵢ` sends finite graded projectives to finite graded projectives. -/
theorem gradedFiniteProjectiveModules_gradedColorRestriction_obj {i : I}
    {M : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))}
    (hM : gradedFiniteProjectiveModules _ M) :
    gradedFiniteProjectiveModules (contentGradedPiece P Λ (n := β.degree) β)
      ((gradedColorRestriction P Λ β i).obj M) := by
  rw [gradedColorRestriction_obj]
  exact gradedFiniteProjectiveModules_shiftObj
    (gradedFiniteProjectiveModules_gradedRestriction_obj P Λ β (Finsupp.single i 1) hM) _

/-- **Graded cyclotomic restriction on graded projective classes**, `[M] ↦ [e(β,ν)M]`, from
`K₀^gr(proj R^Λ(β + ν))` to `K₀^gr(proj R^Λ(β))`. -/
def gradedRestrictionK0 :
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree) β)) :=
  LaurentK0.map.{max u₁ u₂, max u₁ u₂} <| (GradedConflationExact.abelian
      (gradedRestriction.{max u₁ u₂} P Λ β ν) (gradedRestrictionShiftIso P Λ β ν 1)).lift _ _
    isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
    isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
    gradedFiniteProjectiveModules_gradedAbelian_shift
    gradedFiniteProjectiveModules_gradedAbelian_shift
    fun X ↦ gradedFiniteProjectiveModules_gradedRestriction_obj P Λ β ν X.property

/-- Restriction on projective classes sends `[M]` to `[e(β,ν)M]`. -/
@[simp]
theorem gradedRestrictionK0_of
    (X : (gradedFiniteProjectiveModules
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))).FullSubcategory) :
    gradedRestrictionK0 P Λ β ν (LaurentK0.of.{max u₁ u₂} _ X) =
      LaurentK0.of.{max u₁ u₂} _ ⟨(gradedRestriction P Λ β ν).obj X.obj,
        gradedFiniteProjectiveModules_gradedRestriction_obj P Λ β ν X.property⟩ :=
  LaurentK0.map_of.{max u₁ u₂, max u₁ u₂} _ X

variable (i : I)

/-- **The action of `Eᵢ` on graded projective classes**, `[M] ↦ [Eᵢ M]`, from
`K₀^gr(proj R^Λ(β + αᵢ))` to `K₀^gr(proj R^Λ(β))`: restriction multiplied by
`qᵢ^(1 - ⟨hᵢ, Λ - β⟩)`. -/
def gradedColorRestrictionK0 :
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
          (β + Finsupp.single i 1))) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree) β)) :=
  (T (A.symmetrizer i * (1 - A.corootPairing Λ β i)) : LaurentPolynomial ℤ) •
    gradedRestrictionK0 P Λ β (Finsupp.single i 1)

/-- On classes, `Eᵢ` is restriction multiplied by `qᵢ^(1 - ⟨hᵢ, Λ - β⟩)`. -/
theorem gradedColorRestrictionK0_def :
    gradedColorRestrictionK0.{u₁, u₂} P Λ β i =
      (T (A.symmetrizer i * (1 - A.corootPairing Λ β i)) : LaurentPolynomial ℤ) •
        gradedRestrictionK0 P Λ β (Finsupp.single i 1) :=
  (rfl)

/-- The operator `gradedColorRestrictionK0` sends `[M]` to `[Eᵢ M]`. -/
@[simp]
theorem gradedColorRestrictionK0_of
    (X : (gradedFiniteProjectiveModules (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))).FullSubcategory) :
    gradedColorRestrictionK0 P Λ β i (LaurentK0.of.{max u₁ u₂} _ X) =
      LaurentK0.of.{max u₁ u₂} _ ⟨(gradedColorRestriction P Λ β i).obj X.obj,
        gradedFiniteProjectiveModules_gradedColorRestriction_obj P Λ β X.property⟩ := by
  rw [gradedColorRestrictionK0_def, LinearMap.smul_apply, gradedRestrictionK0_of]
  simp only [gradedColorRestriction_obj]
  exact (laurentK0_projective_of_shiftObj ⟨_,
    gradedFiniteProjectiveModules_gradedRestriction_obj P Λ β _ X.property⟩ _).symm

end K0

section Pairing

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} [Fact P.IsHomogeneous] {Λ : I → ℕ}
  {β ν : I →₀ ℕ}

/-- **Cyclotomic induction and restriction are adjoint on projective classes**:
`⟨Ind x, y⟩ = ⟨x, e(β,ν)y⟩` for the pairing `⟨[P], [N]⟩ = gdim Hom(P, N)` of classes of finite
graded projectives, the graded Cartan map being applied to the second class. -/
theorem gradedProjectiveExtEuler_gradedInductionK0
    [HasExt.{max u₁ u₂} (GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ (n := β.degree) β))]
    [HasExt.{max u₁ u₂} (GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β)))
    (y : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))) :
    gradedProjectiveExtEuler _ (gradedInductionK0 P Λ β ν x) (gradedCartanMap _ y) =
      gradedProjectiveExtEuler _ x (gradedCartanMap _ (gradedRestrictionK0 P Λ β ν y)) := by
  refine LinearMap.congr_fun (f := (gradedProjectiveExtEuler _ (gradedInductionK0 P Λ β ν x)).comp
      (gradedCartanMap _))
    (g := ((gradedProjectiveExtEuler _ x).comp (gradedCartanMap _)).comp
      (gradedRestrictionK0 P Λ β ν)) (LaurentK0.hom_ext _ fun ⟨M, hM⟩ ↦ ?_) y
  have := (gradedFiniteProjectiveModules_iff.1 hM).1
  have : Module.Finite k M := .trans (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner M
  simp only [LinearMap.comp_apply, gradedRestrictionK0_of, gradedCartanMap_of,
    gradedProjectiveExtEuler_of_right]
  exact gradedProjectiveExtEulerTarget_gradedInductionK0 M x

/-- **The adjunction formula for `Fᵢ` and `Eᵢ` on projective classes** (Kang–Kashiwara §6):
`⟨Fᵢ x, y⟩ = qᵢ^(⟨hᵢ, Λ - β⟩ - 1) ⟨x, Eᵢ y⟩` with `qᵢ = q^(dᵢ)`, for the pairing
`⟨[P], [N]⟩ = gdim Hom(P, N)` of classes of finite graded projectives. -/
theorem gradedProjectiveExtEuler_gradedInductionK0_single (i : I)
    [HasExt.{max u₁ u₂} (GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ (n := β.degree) β))]
    [HasExt.{max u₁ u₂} (GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1)))]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β)))
    (y : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
        (β + Finsupp.single i 1)))) :
    gradedProjectiveExtEuler _ (gradedInductionK0 P Λ β (Finsupp.single i 1) x)
        (gradedCartanMap _ y) =
      T (A.symmetrizer i * (A.corootPairing Λ β i - 1)) *
        gradedProjectiveExtEuler _ x
          (gradedCartanMap _ (gradedColorRestrictionK0 P Λ β i y)) := by
  rw [gradedProjectiveExtEuler_gradedInductionK0, gradedColorRestrictionK0_def,
    LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, ← mul_assoc, ← T_add,
    ← mul_add, sub_add_sub_cancel, sub_self, mul_zero, T_zero, one_mul]

end Pairing

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
