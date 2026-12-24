/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.RepresentationTheory.KLR.Content.Graded.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.IdempotentLift
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite

/-!
# Graded indecomposable projectives of fixed-content cyclotomic quotients

Over a field and for homogeneous parameters, every finite graded indecomposable projective
module over a fixed-content cyclotomic quotient `R^Λ(ν)` is an internal shift of `R^Λ(ν)ē` for
the image `ē` of a degree-zero idempotent of `R(ν)`, and the classes of these projectives span
`K₀^gr(proj R^Λ(ν))` over `ℤ[q,q⁻¹]`. The finite-dimensional input is
`TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`, and the
lifting input is
`exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq`.

Extension of scalars along `contentMkGradedAlgHom` sends `[R(ν)e]` to `[R^Λ(ν)ē]`,
so these spanning classes are in its image and the induced map on projective `K₀` is
surjective. For arbitrary colour types, apply this result to the parameters and weight
restricted to the finite support of `ν`, as in `ContentCyclotomicQuiverHeckeAlgebra`.

## Main results

* `isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom`: every finite graded
  indecomposable projective `R^Λ(ν)`-module is a shift of `R^Λ(ν)ē` for the image `ē` of a
  degree-zero idempotent of `R(ν)`.
* `span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom`: the classes of these
  `R^Λ(ν)ē` span `K₀^gr(proj R^Λ(ν))` over `ℤ[q,q⁻¹]`.
* `contentMkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`: extension of scalars
  is surjective on fixed-content projective `K₀` for finite colour types.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), §6, for the graded
  indecomposable projectives of cyclotomic quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ} [Fact P.IsHomogeneous]

/-- **The graded indecomposable projectives of `R^Λ(ν)` come from `R(ν)`.** Over a field and for
homogeneous parameters, every finite graded indecomposable projective `R^Λ(ν)`-module is an
internal shift of `R^Λ(ν)e` for the image `e` of an idempotent of degree zero of `R(ν)`. -/
theorem isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom (ν : I →₀ ℕ) :
    IsExhaustiveGradedIndecomposableProjectiveFamily
      (fun a : {a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner //
          a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0 ∧ IsIdempotentElem a} =>
        gradedIdempotentProjective (a.property.2.map (contentMkGradedAlgHom P Λ ν))
          ((contentMkGradedAlgHom P Λ ν).map_mem a.property.1)) := by
  have : Module.Finite k (SetLike.GradeZero.subalgebra (contentGradedPiece P Λ (n := n) ν)) :=
    inferInstanceAs (Module.Finite k (contentGradedPiece P Λ (n := n) ν 0))
  have : IsArtinianRing (contentGradedPiece P Λ (n := n) ν 0) :=
    IsArtinianRing.of_finite k (SetLike.GradeZero.subalgebra (contentGradedPiece P Λ (n := n) ν))
  exact isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map
    (contentMkGradedAlgHom P Λ ν) (fun _ hb => (contentMkGradedAlgHom P Λ ν).map_mem hb)
    fun _ hx hxe => by
      simpa only [contentMkGradedAlgHom_apply, SetLike.mem_coe] using
        exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq ν hx hxe

/-- **The classes `[R^Λ(ν)ē]` span `K₀^gr(proj R^Λ(ν))`** over `ℤ[q,q⁻¹]`, for `ē` running over
the images of the idempotents of degree zero of `R(ν)`, over a field and for homogeneous
parameters. -/
theorem span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom (ν : I →₀ ℕ) :
    Submodule.span (LaurentPolynomial ℤ) (Set.range fun a :
        {a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner //
          a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0 ∧ IsIdempotentElem a} =>
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure
          (contentGradedPiece P Λ (n := n) ν))
        (gradedIdempotentProjective (a.property.2.map (contentMkGradedAlgHom P Λ ν))
          ((contentMkGradedAlgHom P Λ ν).map_mem a.property.1))) = ⊤ :=
  span_range_laurentK0_projective_of_eq_top _
    (isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom ν)

/-- **Every graded projective class of `R^Λ(ν)` comes from `R(ν)`.** Over a field and for
homogeneous parameters, graded extension of scalars along the fixed-content quotient map is
surjective on projective `K₀`: its image contains the spanning classes `[R^Λ(ν)ē]`. -/
theorem contentMkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective (ν : I →₀ ℕ) :
    Function.Surjective
      (contentMkGradedAlgHom P Λ (n := n) ν).gradedFiniteProjectiveModulesK0Extend :=
  (contentMkGradedAlgHom P Λ ν).gradedFiniteProjectiveModulesK0Extend_surjective_of_span
    (span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom ν)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
