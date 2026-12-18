/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.ExtEuler.Basic

/-!
# Cyclotomic divided powers on projective classes

Normalized divided-power induction induces a Laurent-linear map on the Grothendieck groups
of finite graded projectives. It sends `[P]` to `[Fᵢ^(m)P]`; the normalization contributes
`q^(dᵢ choose(m,2))`. In particular its value on a degree-zero idempotent projective is the
class of the corresponding induced ideal, shifted by this amount.

Over a field, Frobenius reciprocity gives the normalized pairing formula
`⟨Fᵢ^(m)x, N⟩ = q^(dᵢ(m(⟨hᵢ,Λ - β⟩ - 1) - m(m-1))) ⟨x, Eᵢ^(m)N⟩`.
The pairing is conjugate-linear in the projective class. The formula includes both the
induction shift and the restriction shift; their sum is the exponent of the correction to
the normalized adjunction. It holds for every finite-dimensional graded target module.

Induction on projective classes is defined over any commutative ring, with homogeneous
parameters. It requires no projectivity or flatness of the induction bimodule over the
smaller algebra: induction already preserves finite projectives.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the normalized cyclotomic functors.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the normalization of divided-power projectives.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open GradedModuleCat

universe u₁ u₂

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I]
  {A : SymmetrizableDatum I}

section K0

variable [CommRing k] (P : Parameters A k) [Fact P.IsHomogeneous]
  (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- Normalized divided-power induction on projective classes: `[P] ↦ [Fᵢ^(m)P]`. -/
def gradedDividedPowerInductionK0 :
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β)) →ₗ[LaurentPolynomial ℤ]
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
        (β + Finsupp.single i m))) :=
  (T ((A.symmetrizer i : ℤ) * m.choose 2) : LaurentPolynomial ℤ) •
    IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
      (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)

/-- Divided-power induction preserves finite graded projectives, including its normalizing
shift. -/
theorem gradedFiniteProjectiveModules_gradedDividedPowerInductionFunctor_obj
    (X : (gradedFiniteProjectiveModules
      (contentGradedPiece P Λ (n := β.degree) β)).FullSubcategory) :
    gradedFiniteProjectiveModules
      (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
        (β + Finsupp.single i m))
      ((gradedDividedPowerInductionFunctor P Λ β i m).obj X.obj) :=
  gradedFiniteProjectiveModules_shiftObj
    ((IsIdempotentElem.gradedFiniteProjectiveModulesInduction
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
      (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).obj X).property _

/-- The Laurent-linear operator is the class of the actual normalized induction functor. -/
@[simp]
theorem gradedDividedPowerInductionK0_of
    (X : (gradedFiniteProjectiveModules
      (contentGradedPiece P Λ (n := β.degree) β)).FullSubcategory) :
    gradedDividedPowerInductionK0 P Λ β i m (LaurentK0.of _ X) =
      LaurentK0.of _ ⟨(gradedDividedPowerInductionFunctor P Λ β i m).obj X.obj,
        gradedFiniteProjectiveModules_gradedDividedPowerInductionFunctor_obj P Λ β i m X⟩ := by
  rw [gradedDividedPowerInductionK0, LinearMap.smul_apply,
    IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_of,
    ← laurentK0_projective_of_shiftObj]
  rfl

/-- On a degree-zero idempotent projective, divided-power induction gives the induced
idempotent ideal with its divided-power normalization. -/
@[simp↓]
theorem gradedDividedPowerInductionK0_gradedIdempotentProjective
    {f : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (hf : IsIdempotentElem f) (hf₀ : f ∈ contentGradedPiece P Λ β 0) :
    gradedDividedPowerInductionK0 P Λ β i m
        (LaurentK0.of.{max u₁ u₂} _ (gradedIdempotentProjective hf hf₀)) =
      (T ((A.symmetrizer i : ℤ) * m.choose 2) : LaurentPolynomial ℤ) •
        LaurentK0.of.{max u₁ u₂} _ (gradedIdempotentProjective
          (IsIdempotentElem.Corner.isIdempotentElem_val
            (hf.map (contentDividedPowerInductionMap P Λ β i m)))
          (((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).mem_grading_iff
            (contentGradedPiece P Λ (β + Finsupp.single i m)) 0 _).1
            (contentDividedPowerInductionMap_mem_grading P Λ β i m hf₀))) := by
  rw [gradedDividedPowerInductionK0, LinearMap.smul_apply,
    IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective]

end K0

section Pairing

variable [Field k] (P : Parameters A k) [Fact P.IsHomogeneous]
  (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

private def dividedPowerRestrictionShiftIso
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    (restrictScalars (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).obj
      ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerObj
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) N) ≅
    ((gradedDividedPowerRestriction P Λ β i m).obj N).shiftObj
      (-((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + m.choose 2))) :=
  isoMk (gradedDividedPowerRestrictionLinearEquiv P Λ β i m N) fun p x ↦ by
    rw [mem_shiftObj_piece_iff, mem_gradedDividedPowerRestriction_obj_piece_iff,
      gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv]
    simp only [sub_neg_eq_add, add_sub_cancel_right]
    exact IsIdempotentElem.mem_gradedCornerObj_piece_iff
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) N

/-- Frobenius reciprocity for normalized divided-power induction on graded Hom coordinates.
The exponent is the sum of the shifts of induction and restriction. -/
theorem gradedHomShiftCoordinate_gradedDividedPowerInductionK0
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)))
    [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedHomShiftCoordinate N (gradedDividedPowerInductionK0 P Λ β i m x) =
      T ((A.symmetrizer i : ℤ) *
        (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) *
        gradedHomShiftCoordinate ((gradedDividedPowerRestriction P Λ β i m).obj N) x := by
  rw [gradedDividedPowerInductionK0, LinearMap.smul_apply, map_smul, smul_eq_mul,
    IsIdempotentElem.gradedHomShiftCoordinate_gradedFiniteProjectiveModulesK0Induction]
  -- The generic coordinate uses the corner functor's object; the comparison uses its
  -- characteristic corner object, which agrees after unfolding the functor.
  erw [LinearMap.congr_fun
    (Iso.gradedHomShiftCoordinate_congr (dividedPowerRestrictionShiftIso P Λ β i m N)) x,
    gradedHomShiftCoordinate_shiftObj, neg_neg, ← mul_assoc, ← T_add]
  congr 2
  ring

/-- **The normalized divided-power pairing formula**:
`⟨Fᵢ^(m)x, N⟩ = q^(dᵢ(m(⟨hᵢ,Λ - β⟩ - 1) - m(m-1))) ⟨x, Eᵢ^(m)N⟩`.
It holds for arbitrary projective classes and finite-dimensional graded target modules. -/
theorem gradedProjectiveExtEulerTarget_gradedDividedPowerInductionK0
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)))
    [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedProjectiveExtEulerTarget N (gradedDividedPowerInductionK0 P Λ β i m x) =
      T ((A.symmetrizer i : ℤ) *
        (m * (A.corootPairing Λ β i - 1) - 2 * m.choose 2)) *
        gradedProjectiveExtEulerTarget ((gradedDividedPowerRestriction P Λ β i m).obj N) x := by
  rw [gradedProjectiveExtEulerTarget_apply, gradedProjectiveExtEulerTarget_apply,
    gradedHomShiftCoordinate_gradedDividedPowerInductionK0, map_mul, invert_T]
  congr 2
  ring

end Pairing

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
