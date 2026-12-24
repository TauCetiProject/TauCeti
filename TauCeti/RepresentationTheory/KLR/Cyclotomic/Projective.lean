/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.IdempotentLift
public import TauCeti.RepresentationTheory.KLR.Graded.Finite

/-!
# Graded indecomposable projectives of cyclotomic quiver Hecke algebras

Over a field and for homogeneous parameters, `R^Λₙ` is a finite-dimensional graded algebra, and
every finite graded indecomposable projective `R^Λₙ`-module is a shift of `R^Λₙ e` for a
primitive idempotent `e` of its degree-zero part
(`TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`).
Lifting `e` to `Rₙ`
(`exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq`)
shows that these projectives are the `R^Λₙ ē` for the images `ē` of degree-zero idempotents of
`Rₙ`, and so their classes span `K₀^gr(proj R^Λₙ)`.

Graded extension of scalars `P ↦ R^Λₙ ⊗_(Rₙ) P` along the quotient map
(`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`) sends `[Rₙ e]` to `[R^Λₙ ē]`, since
`R^Λₙ ⊗_(Rₙ) Rₙ e ≅ R^Λₙ ē`, so the spanning statement makes it surjective
(`mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`). This concerns the total
strand algebra for finite colour types. Fixed-content surjectivity
`K₀(R(ν)) → K₀(R^Λ(ν))`, also for finite colour types, is proved in
`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Projective`. For an arbitrary colour type,
`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra` is by definition such a quotient for the data
restricted to the finite support of `ν`, so that theorem applies to it.

## Main results

* `isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom`: the `R^Λₙ ē` exhaust the finite
  graded indecomposable projective `R^Λₙ`-modules up to shift.
* `span_range_laurentK0_gradedIdempotentProjective_mkAlgHom`: their classes span
  `K₀^gr(proj R^Λₙ)` over `ℤ[q,q⁻¹]`.
* `mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective`: every class of
  `K₀^gr(proj R^Λₙ)` comes from `Rₙ` by extension of scalars.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), §6, for the graded
  indecomposable projectives of cyclotomic quiver Hecke algebras.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ} [Fact P.IsHomogeneous]

/-- **The graded indecomposable projectives of `R^Λₙ` come from `Rₙ`.** Over a field and for
homogeneous parameters, every finite graded indecomposable projective `R^Λₙ`-module is an
internal shift of `R^Λₙ e` for the image `e` of an idempotent of degree zero of `Rₙ`. -/
theorem isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom :
    IsExhaustiveGradedIndecomposableProjectiveFamily
      (fun a : {a : QuiverHeckeAlgebra P n //
          a ∈ QuiverHeckeAlgebra.gradedPiece P n 0 ∧ IsIdempotentElem a} =>
        gradedIdempotentProjective (a.property.2.map (mkAlgHom (Λ := Λ)))
          (mkAlgHom_mem_gradedPiece a.property.1)) := by
  have : Module.Finite k (SetLike.GradeZero.subalgebra (gradedPiece P n Λ)) :=
    inferInstanceAs (Module.Finite k (gradedPiece P n Λ 0))
  have : IsArtinianRing (gradedPiece P n Λ 0) :=
    IsArtinianRing.of_finite k (SetLike.GradeZero.subalgebra (gradedPiece P n Λ))
  exact isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map
    mkAlgHom (fun _ hb => mkAlgHom_mem_gradedPiece hb)
    fun _ hx hxe => exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq hx hxe

/-- **The classes `[R^Λₙ ē]` span `K₀^gr(proj R^Λₙ)`** over `ℤ[q,q⁻¹]`, for `ē` running over the
images of the idempotents of degree zero of `Rₙ`, over a field and for homogeneous parameters. -/
theorem span_range_laurentK0_gradedIdempotentProjective_mkAlgHom :
    Submodule.span (LaurentPolynomial ℤ) (Set.range fun a : {a : QuiverHeckeAlgebra P n //
        a ∈ QuiverHeckeAlgebra.gradedPiece P n 0 ∧ IsIdempotentElem a} =>
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P n Λ))
        (gradedIdempotentProjective (a.property.2.map (mkAlgHom (Λ := Λ)))
          (mkAlgHom_mem_gradedPiece a.property.1))) = ⊤ :=
  span_range_laurentK0_projective_of_eq_top _
    isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom

/-- **Every graded projective class of `R^Λₙ` comes from `Rₙ`.** Over a field and for homogeneous
parameters, graded extension of scalars `K₀^gr(proj Rₙ) → K₀^gr(proj R^Λₙ)`,
`[P] ↦ [R^Λₙ ⊗_(Rₙ) P]`, is surjective: its image contains the classes `[R^Λₙ ē]`, which span. -/
theorem mkGradedAlgHom_gradedFiniteProjectiveModulesK0Extend_surjective :
    Function.Surjective
      (mkGradedAlgHom (P := P) (n := n) (Λ := Λ)).gradedFiniteProjectiveModulesK0Extend := by
  apply GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_surjective_of_span
  simpa only [mkGradedAlgHom_apply] using
    (span_range_laurentK0_gradedIdempotentProjective_mkAlgHom (P := P) (Λ := Λ) (n := n))

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
