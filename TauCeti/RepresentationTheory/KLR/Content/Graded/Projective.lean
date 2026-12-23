/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.DegreeZero
public import TauCeti.RepresentationTheory.KLR.Content.Graded.Finite

/-!
# Graded indecomposable projectives of fixed-content quiver Hecke algebras

Over a field and for homogeneous parameters, the fixed-content quiver Hecke algebra `R(ν)` is
infinite-dimensional, but its homogeneous pieces are finite-dimensional and vanish in sufficiently
negative degree. So the category of finitely generated graded projective `R(ν)`-modules is
Hom-finite, and graded Krull–Schmidt applies to it: every finitely generated graded projective is
a finite direct sum of indecomposables, and every indecomposable one is a shift `R(ν) f⟨d⟩` of the
projective of an idempotent `f` primitive in the finite-dimensional degree-zero part `R(ν)₀`.
Finitely many of these, pairwise non-isomorphic up to shift, have classes forming a basis of the
Laurent Grothendieck group `K₀^gr(proj R(ν))` over `ℤ[q, q⁻¹]`, which is therefore free of finite
rank.

## Main results

*
  `exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective_content`:
  every finite graded indecomposable projective `R(ν)`-module is a shift of `R(ν) f` for an
  idempotent `f` of degree zero, primitive in `R(ν)₀`.
* `TauCeti.KLR.QuiverHeckeAlgebra.exists_basis_laurentK0_gradedIdempotentProjective_content`:
  finitely many such `R(ν) f`
  have classes forming a `ℤ[q, q⁻¹]`-basis of `K₀^gr(proj R(ν))`.
* The instances `Module.Free` and `Module.Finite` for `K₀^gr(proj R(ν))` over `ℤ[q, q⁻¹]`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.5 (`K₀(R(ν))` is free over `ℤ[q, q⁻¹]` on the indecomposable projectives up to shift).
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ} [Fact P.IsHomogeneous] (ν : I →₀ ℕ)

/-- **Every finite graded indecomposable projective `R(ν)`-module is a shift of `R(ν) f`** for an
idempotent `f` of degree zero that is primitive in the finite-dimensional degree-zero part
`R(ν)₀`. -/
theorem exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective_content
    (M : (gradedFiniteProjectiveModules (contentGradedPiece P (n := n) ν)).FullSubcategory)
    (hM : Indecomposable M) :
    ∃ (f : contentGradedPiece P ν 0) (hf : IsPrimitiveIdempotent f) (d : ℤ),
      Nonempty (M ≅ ⟨(gradedIdempotentProjective
          (SetLike.GradeZero.isIdempotentElem_coe.2 hf.isIdempotentElem) f.property).obj.shiftObj d,
        gradedFiniteProjectiveModules_shiftObj (gradedIdempotentProjective _ _).property d⟩) :=
  exists_isPrimitiveIdempotent_nonempty_iso_shiftObj_gradedIdempotentProjective M hM

/-- **The projectives `R(ν) f` of primitive degree-zero idempotents give a basis of
`K₀^gr(proj R(ν))`**: there are
finitely many idempotents `fⱼ` of degree zero, primitive in `R(ν)₀`, whose classes `[R(ν) fⱼ]`
form a `ℤ[q, q⁻¹]`-basis of the Laurent Grothendieck group of finite graded projective
`R(ν)`-modules. -/
theorem exists_basis_laurentK0_gradedIdempotentProjective_content :
    ∃ (J : Type) (_ : Finite J) (f : J → contentGradedPiece P (n := n) ν 0)
      (hf : ∀ j, IsPrimitiveIdempotent (f j))
      (B : Module.Basis J (LaurentPolynomial ℤ) (LaurentK0.{max u v}
        (gradedFiniteProjectiveModulesExactStructure (contentGradedPiece P (n := n) ν)))),
      (∀ j, B j = LaurentK0.of.{max u v}
        (gradedFiniteProjectiveModulesExactStructure (contentGradedPiece P (n := n) ν))
        (gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
          (hf j).isIdempotentElem) (f j).property)) ∧
      IsExhaustiveGradedIndecomposableProjectiveFamily (fun j ↦ gradedIdempotentProjective
        (SetLike.GradeZero.isIdempotentElem_coe.2 (hf j).isIdempotentElem) (f j).property) ∧
      Pairwise fun i j ↦ ∀ d, IsEmpty
        (gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
          (hf i).isIdempotentElem) (f i).property ≅
          ⟨(gradedIdempotentProjective (SetLike.GradeZero.isIdempotentElem_coe.2
            (hf j).isIdempotentElem) (f j).property).obj.shiftObj d,
            gradedFiniteProjectiveModules_shiftObj (gradedIdempotentProjective _ _).property d⟩) :=
  exists_basis_laurentK0_gradedIdempotentProjective
    (exists_forall_lt_contentGradedPiece_eq_bot P ν).choose_spec

/-- The Laurent Grothendieck group of finite graded projective `R(ν)`-modules is free over
`ℤ[q, q⁻¹]`. -/
instance : Module.Free (LaurentPolynomial ℤ) (LaurentK0.{max u v}
    (gradedFiniteProjectiveModulesExactStructure (contentGradedPiece P (n := n) ν))) := by
  obtain ⟨J, -, -, -, B, -⟩ :=
    exists_basis_laurentK0_gradedIdempotentProjective_content P (n := n) ν
  exact .of_basis B

/-- The Laurent Grothendieck group of finite graded projective `R(ν)`-modules is finitely
generated over `ℤ[q, q⁻¹]`. -/
instance : Module.Finite (LaurentPolynomial ℤ) (LaurentK0.{max u v}
    (gradedFiniteProjectiveModulesExactStructure (contentGradedPiece P (n := n) ν))) := by
  obtain ⟨J, _, -, -, B, -⟩ :=
    exists_basis_laurentK0_gradedIdempotentProjective_content P (n := n) ν
  exact .of_basis B

end TauCeti.KLR.QuiverHeckeAlgebra
