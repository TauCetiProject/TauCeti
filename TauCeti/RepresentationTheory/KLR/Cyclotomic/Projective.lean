/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.IdempotentLift
public import TauCeti.RepresentationTheory.KLR.GradedFinite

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

Once the isomorphism `R^Λₙ ⊗_(Rₙ) Rₙ e ≅ R^Λₙ ē` and the graded Grothendieck group of `Rₙ` are
available, this spanning statement gives the surjectivity of extension of scalars along
`Rₙ → R^Λₙ` on graded projective classes; that consequence is not formalized here.

## Main results

* `isExhaustiveGradedIndecomposableProjectiveFamily_mkAlgHom`: the `R^Λₙ ē` exhaust the finite
  graded indecomposable projective `R^Λₙ`-modules up to shift.
* `span_range_laurentK0_gradedIdempotentProjective_mkAlgHom`: their classes span
  `K₀^gr(proj R^Λₙ)` over `ℤ[q,q⁻¹]`.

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
          (mkAlgHom_mem_gradedPiece a.property.1)) :=
  isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map mkAlgHom
    (fun _ hb => mkAlgHom_mem_gradedPiece hb)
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

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
