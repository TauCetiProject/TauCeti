/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.BaseFinite
public import TauCeti.RepresentationTheory.KLR.Content.Grading

/-!
# Characters of graded modules over quiver Hecke algebras

Let `k` be a field and `ν` a content of height `n`. The **character** of a finite-dimensional
graded module `M` over the fixed-content quiver Hecke algebra `R(ν)` is

`ch M = ∑_i gdim(e(i) M) · i`,

the sum over the sequences `i` of length `n`, a `ℤ[q,q⁻¹]`-linear combination of words in the
colours. Like the quantum shuffle product `TauCeti.SymmetrizableDatum.quantumShuffle`, it is
given by the function `i ↦ gdim(e(i) M)` of its coefficients. It is additive on short exact
sequences and is multiplied by `q` when the grading is shifted up by one, so it is defined on the
graded Grothendieck group of finite-dimensional graded modules, as a `ℤ[q,q⁻¹]`-linear map. Only
the sequences of content `ν` contribute.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentCharacter`: the character, as a linear map on the graded
  Grothendieck group.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.contentCharacter_apply`: the coefficient of `i` is the idempotent
  coordinate at `e(i)`.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentCharacter_of_apply`: the coefficient of `i` in `ch M` is
  `gdim(e(i) M)`.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentCharacter_apply_eq_zero`: sequences of content other than
  `ν` do not occur.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  for characters of graded modules.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I]
  {A : SymmetrizableDatum I} {n : ℕ}

variable [Field k] (P : Parameters A k) (ν : I →₀ ℕ)

/-- **The character** `ch : G₀^gr(fdmod R(ν)) → ℤ[q,q⁻¹]·Seq`, sending the class of a
finite-dimensional graded `R(ν)`-module `M` to `∑_i gdim(e(i) M) · i`. -/
def contentCharacter :
    LaurentK0.{max u₁ u₂} (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν))
      →ₗ[ℤ[T;T⁻¹]] ((Fin n → I) → ℤ[T;T⁻¹]) :=
  LinearMap.pi fun i ↦ gradedBaseFiniteIdempotentCoordinate (isIdempotentElem_compress_e ν i)
    (compress_e_mem_contentGradedPiece P ν i)

/-- The coefficient of `i` in the character of a class `x` is its idempotent coordinate at
`e(i)`. -/
theorem contentCharacter_apply
    (x : LaurentK0.{max u₁ u₂}
      (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν)))
    (i : Fin n → I) :
    contentCharacter P ν x i =
      gradedBaseFiniteIdempotentCoordinate (isIdempotentElem_compress_e ν i)
        (compress_e_mem_contentGradedPiece P ν i) x :=
  (rfl)

/-- The coefficient of `i` in the character of `M` is the graded dimension of `e(i) M`. -/
@[simp]
theorem contentCharacter_of_apply
    (M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) ν)).FullSubcategory)
    (i : Fin n → I) :
    contentCharacter P ν (LaurentK0.of.{max u₁ u₂}
        (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν)) M) i =
      M.obj.smulGradedDimension
        ((isIdempotentElem_contentIdempotent (P := P) ν).compress (e i)) := by
  rw [contentCharacter_apply, gradedBaseFiniteIdempotentCoordinate_of]

/-- **Characters of `R(ν)`-modules are combinations of sequences of content `ν`.** -/
@[simp]
theorem contentCharacter_apply_eq_zero {i : Fin n → I} (hi : content i ≠ ν)
    (x : LaurentK0.{max u₁ u₂}
      (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν))) :
    contentCharacter P ν x i = 0 := by
  have h : LinearMap.proj i ∘ₗ contentCharacter P ν = 0 := LaurentK0.hom_ext _ fun M ↦ by simp [hi]
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun h x

end TauCeti.KLR.QuiverHeckeAlgebra
