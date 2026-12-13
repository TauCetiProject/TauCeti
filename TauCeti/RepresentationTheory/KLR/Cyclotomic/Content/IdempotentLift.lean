/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.RepresentationTheory.KLR.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RingTheory.Idempotents.Lifting.Grading

/-!
# Lifting degree-zero idempotents from cyclotomic quotients

Let `k` be an Artinian commutative coefficient ring, for example a field, and suppose the
degree-zero part `R(ν)₀` of the fixed-content quiver Hecke algebra is integral over `k`, as it is
for homogeneous parameters. Then every idempotent of degree zero of a fixed-content cyclotomic
quotient `R^Λ(ν)` is the image of an idempotent of degree zero of `R(ν)`. The analogous statement
for the cyclotomic quotient `R^Λₙ` of the quiver Hecke algebra `Rₙ` on `n` strands is
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_isIdempotentElem_mem_gradedPiece_zero_mkAlgHom_eq`.

The quotient map `R(ν) → R^Λ(ν)` maps the degree-`d` piece onto the degree-`d` piece
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentGradedPiece_eq_map`), for all parameters.
For homogeneous parameters the degree-zero piece `R(ν)₀` is a finite `k`-module
(`TauCeti.KLR.QuiverHeckeAlgebra.instFiniteContentGradedPiece`). Whenever `R(ν)₀` is integral
over `k`, idempotents lift along the surjection
`R(ν)₀ → R^Λ(ν)₀` (`SetLike.GradeZero.exists_isIdempotentElem_map_eq`). This needs no condition
on the kernel of the degree-zero restriction, the intersection of the full cyclotomic ideal
with `R(ν)₀`.

Over a field, the graded indecomposable projective `R^Λ(ν)`-modules are the shifts of the
`R^Λ(ν)e` for primitive idempotents `e` of `R^Λ(ν)₀`. If `e'` is an idempotent of `R(ν)₀`
lifting `e`, then `R^Λ(ν)e` is the base change of the projective `R(ν)e'`. This is the reason
extension of scalars is surjective on the split Grothendieck groups of finitely generated
graded projective modules.

## Main results

* `exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq`:
  degree-zero idempotents of `R^Λ(ν)` lift to degree-zero idempotents of `R(ν)`.
* `isExhaustiveGradedIndecomposableProjectiveFamily_contentMkGradedAlgHom`: over a field and for
  homogeneous parameters, every finite graded indecomposable projective `R^Λ(ν)`-module is a
  shift of `R^Λ(ν)e` for the image `e` of a degree-zero idempotent of `R(ν)`.
* `span_range_laurentK0_gradedIdempotentProjective_contentMkGradedAlgHom`: the classes of these
  `R^Λ(ν)e` span `K₀^gr(proj R^Λ(ν))` over `ℤ[q,q⁻¹]`.

The finite-dimensional input is
`TauCeti.exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the surjectivity of
  `K₀(R(ν)) → K₀(R^Λ(ν))`.
* `IsIntegral.exists_isIdempotentElem_mem_adjoin_map_eq` for the integral lifting argument.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

section Lifting

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

variable [IsArtinianRing k]

/-- **Degree-zero idempotents lift from fixed-content cyclotomic quotients.** If the degree-zero
part of `R(ν)` is integral over an Artinian commutative ring, for example for homogeneous
parameters, every idempotent of degree zero of `R^Λ(ν)` is the image of an idempotent of degree
zero of `R(ν)`. -/
theorem exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq
    (ν : I →₀ ℕ)
    [Algebra.IsIntegral k (QuiverHeckeAlgebra.contentGradedPiece P (n := n) ν 0)]
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner}
    (hx : x ∈ contentGradedPiece P Λ ν 0) (hxe : IsIdempotentElem x) :
    ∃ a ∈ QuiverHeckeAlgebra.contentGradedPiece P ν 0, IsIdempotentElem a ∧
      contentMkAlgHom ν a = x := by
  rw [contentGradedPiece_eq_map] at hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hx
  exact SetLike.GradeZero.exists_isIdempotentElem_map_eq _ (contentMkAlgHom ν) hb hxe

end Lifting

section Projective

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
          ((contentMkGradedAlgHom P Λ ν).map_mem a.property.1)) :=
  isExhaustiveGradedIndecomposableProjectiveFamily_gradedIdempotentProjective_map
    (contentMkGradedAlgHom P Λ ν) (fun _ hb => (contentMkGradedAlgHom P Λ ν).map_mem hb)
    fun _ hx hxe => by
      simpa only [contentMkGradedAlgHom_apply, SetLike.mem_coe] using
        exists_isIdempotentElem_mem_contentGradedPiece_zero_contentMkAlgHom_eq ν hx hxe

/-- **The classes `[R^Λ(ν)ē]` span `K₀^gr(proj R^Λ(ν))`** over `ℤ[q,q⁻¹]`, for `ē` running over
the images of the idempotents of degree zero of `R(ν)`, over a field and for homogeneous
parameters. As `R^Λ(ν) ⊗_(R(ν)) R(ν)e ≅ R^Λ(ν)ē`, extension of scalars along `R(ν) → R^Λ(ν)` is
onto on graded projective classes. -/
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

end Projective

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
