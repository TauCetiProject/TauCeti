/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.ExtEuler.Basic

/-!
# Frobenius reciprocity for the cyclotomic functors on graded classes

Over a field and for homogeneous parameters, graded cyclotomic induction
`M ↦ R^Λ(β + ν)e(β,ν) ⊗_{R^Λ(β)} M` sends finitely generated graded projectives to finitely
generated graded projectives, so it acts on graded Grothendieck groups of projectives
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionK0`). For `ν = αᵢ` this is the action
of the functor `Fᵢ`. No exactness of induction is needed for this.

Pair a class `x` of finite graded projective `R^Λ(β)`-modules with a finite-dimensional graded
module `N` by `⟨x, N⟩ = ∑_d dim_k Hom(P, N)_d q^d` for `[P] = x`
(`TauCeti.gradedProjectiveExtEulerTarget`), q-antilinear in `x`. Graded Frobenius reciprocity
`Hom(Ind P, N) ≅ Hom(P, e(β,ν)N)` gives `⟨Ind x, N⟩ = ⟨x, e(β,ν)N⟩`. With the shift
`⟨dᵢ(1 - ⟨hᵢ, Λ - β⟩)⟩` in the definition of `Eᵢ`, this becomes the adjunction formula of
Kang–Kashiwara §6,

`⟨Fᵢ x, N⟩ = qᵢ^(⟨hᵢ, Λ - β⟩ - 1) ⟨x, Eᵢ N⟩`, where `qᵢ = q^(dᵢ)`.

When `N` is itself the class of a graded projective (the cyclotomic quotient is
finite-dimensional), this is the pairing `⟨[P], [P']⟩ = gdim Hom(P, P')` on graded projective
classes.

## Main definitions

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionK0`: graded cyclotomic induction on
  graded Grothendieck groups of finite graded projectives.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedHomShiftCoordinate_gradedInductionK0` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEulerTarget_gradedInductionK0`:
  `⟨Ind x, N⟩ = ⟨x, e(β,ν)N⟩`.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedProjectiveExtEulerTarget_gradedInductionK0_single`
  (the adjunction formula): `⟨Fᵢ x, N⟩ = qᵢ^(⟨hᵢ, Λ - β⟩ - 1) ⟨x, Eᵢ N⟩`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. 190 (2012), §6.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂

section K0

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous] (Λ : I → ℕ)
  (β ν : I →₀ ℕ)

/-- **Graded cyclotomic induction on graded projective classes**, `[M] ↦ [R^Λ(β + ν)e(β,ν) ⊗ M]`,
from `K₀^gr(proj R^Λ(β))` to `K₀^gr(proj R^Λ(β + ν))`. For `ν = Finsupp.single i 1` it is the
action of `Fᵢ`. -/
abbrev gradedInductionK0 :
    LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree) β)) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
        (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) :=
  IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)
    (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)

end K0

section Pairing

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} [Fact P.IsHomogeneous] {Λ : I → ℕ}
  {β ν : I →₀ ℕ}

/-- **Frobenius reciprocity on graded Hom dimensions** for cyclotomic induction:
`∑ⱼ dim_k Hom(Ind P, N{j}) qʲ = ∑ⱼ dim_k Hom(P, (e(β,ν)N){j}) qʲ`. -/
theorem gradedHomShiftCoordinate_gradedInductionK0
    (N : GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedHomShiftCoordinate N (gradedInductionK0 P Λ β ν x) =
      gradedHomShiftCoordinate ((gradedRestriction P Λ β ν).obj N) x := by
  rw [IsIdempotentElem.gradedHomShiftCoordinate_gradedFiniteProjectiveModulesK0Induction]
  exact LinearMap.congr_fun (Iso.gradedHomShiftCoordinate_congr
    (M := (GradedModuleCat.restrictScalars _ _).obj
      ((IsIdempotentElem.gradedCornerFunctor _ _).obj N))
    ((gradedCornerFunctorCompRestrictScalarsIso P Λ β ν).app N)) x

/-- **Cyclotomic induction is adjoint to restriction on graded classes**: `⟨Ind x, N⟩ =
⟨x, e(β,ν)N⟩` for the pairing `⟨[P], N⟩ = gdim Hom(P, N)` of graded projective classes with
finite-dimensional graded modules. -/
theorem gradedProjectiveExtEulerTarget_gradedInductionK0
    (N : GradedModuleCat.{max u₁ u₂}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedProjectiveExtEulerTarget N (gradedInductionK0 P Λ β ν x) =
      gradedProjectiveExtEulerTarget ((gradedRestriction P Λ β ν).obj N) x := by
  rw [gradedProjectiveExtEulerTarget_apply, gradedProjectiveExtEulerTarget_apply,
    gradedHomShiftCoordinate_gradedInductionK0]

variable (i : I)

/-- Frobenius reciprocity for `Fᵢ` and the normalized `Eᵢ` on graded Hom dimensions. The right
adjoint of `Fᵢ` is the unshifted restriction `e(β,i)`; the normalized `Eᵢ` is its shift by
`⟨dᵢ(1 - ⟨hᵢ, Λ - β⟩)⟩`, which appears as the factor `q^(dᵢ(1 - ⟨hᵢ, Λ - β⟩))`. -/
theorem gradedHomShiftCoordinate_gradedInductionK0_single
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedHomShiftCoordinate N (gradedInductionK0 P Λ β (Finsupp.single i 1) x) =
      T (A.symmetrizer i * (1 - A.corootPairing Λ β i)) *
        gradedHomShiftCoordinate ((gradedColorRestriction P Λ β i).obj N) x := by
  -- `Eᵢ N` is the shift of `e(β,i)N`, with the finiteness instance of the shifted module.
  have h : gradedHomShiftCoordinate ((gradedColorRestriction P Λ β i).obj N) x =
      T (-(A.symmetrizer i * (1 - A.corootPairing Λ β i))) *
        gradedHomShiftCoordinate ((gradedRestriction P Λ β (Finsupp.single i 1)).obj N) x :=
    gradedHomShiftCoordinate_shiftObj _ _ x
  rw [gradedHomShiftCoordinate_gradedInductionK0, h, ← mul_assoc, ← T_add, add_neg_cancel,
    T_zero, one_mul]

/-- **The adjunction formula for `Fᵢ` and `Eᵢ`** (Kang–Kashiwara §6): for a class `x` of graded
projective `R^Λ(β)`-modules and a finite-dimensional graded `R^Λ(β + αᵢ)`-module `N`,
`⟨Fᵢ x, N⟩ = qᵢ^(⟨hᵢ, Λ - β⟩ - 1) ⟨x, Eᵢ N⟩` with `qᵢ = q^(dᵢ)`, for the pairing
`⟨[P], N⟩ = gdim Hom(P, N)`. -/
theorem gradedProjectiveExtEulerTarget_gradedInductionK0_single
    (N : GradedModuleCat.{max u₁ u₂} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) [Module.Finite k N]
    (x : LaurentK0.{max u₁ u₂} (gradedFiniteProjectiveModulesExactStructure
      (contentGradedPiece P Λ (n := β.degree) β))) :
    gradedProjectiveExtEulerTarget N (gradedInductionK0 P Λ β (Finsupp.single i 1) x) =
      T (A.symmetrizer i * (A.corootPairing Λ β i - 1)) *
        gradedProjectiveExtEulerTarget ((gradedColorRestriction P Λ β i).obj N) x := by
  rw [gradedProjectiveExtEulerTarget_apply, gradedProjectiveExtEulerTarget_apply,
    gradedHomShiftCoordinate_gradedInductionK0_single, map_mul, invert_T]
  congr 2
  ring

end Pairing

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
