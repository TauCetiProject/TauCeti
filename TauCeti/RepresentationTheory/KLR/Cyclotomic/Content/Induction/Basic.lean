/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction

/-!
# Cyclotomic induction and Frobenius reciprocity

Cyclotomic induction from content `β` to content `β + ν` is tensoring with
`R^Λ(β + ν)e(β,ν)` over `R^Λ(β)`. The final block has prescribed content `ν`, but its
algebra does not act on the input. In particular, taking `ν` to be a simple root gives
the unshifted functor `Fᵢ`.

The initial-block scalar map takes values in the corner at `e(β,ν)` inside the
fixed-content algebra. Induction along this map is left adjoint to the existing
cyclotomic restriction functor: the generic corner adjunction is transported along
`cornerFunctorCompRestrictScalarsIso`. Frobenius reciprocity sends a map `f` out of an
induced module to `m ↦ f(e(β,ν) ⊗ m)`. Tensors are the generic
`IsIdempotentElem.Induction.tmul`, so the generic tensor API applies to them (for instance
`IsIdempotentElem.Induction.functor_map_tmul` evaluates induced maps), and right
exactness is the generic instance making corner induction a left adjoint.

These constructions require neither a field nor projectivity of the induction bimodule.
They hold for all parameters. Exactness of induction is a separate result.

For homogeneous parameters, `gradedInductionFunctor` is graded cyclotomic induction: the
tensor `b e(β,ν) ⊗ m` of homogeneous elements has degree `|b| + |m|`, with no shift. For
`ν = αᵢ` it is the graded functor `Fᵢ`. It is left adjoint to graded restriction
(`gradedInductionAdjunction`), with the same formulas as in the ungraded case, so degree-zero
maps `Fᵢ M → N` correspond to degree-zero maps from `M` to the unshifted restriction of `N`.
The graded restriction functor and the graded corner functor followed by restriction of
scalars along the induction map agree (`gradedCornerFunctorCompRestrictScalarsIso`); this
identification holds for all parameters. Forgetting the grading recovers ungraded induction by
the generic `IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)

/-- Cyclotomic induction `R^Λ(β + ν)e(β,ν) ⊗_{R^Λ(β)} -`.
For `ν = Finsupp.single i 1`, this is the unshifted cyclotomic functor `Fᵢ`. -/
abbrev inductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν))

/-- Frobenius reciprocity for cyclotomic induction and unshifted restriction. -/
def inductionAdjunction : inductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⊣ restriction P Λ β ν :=
  (IsIdempotentElem.Induction.adjunction
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν))).ofNatIsoRight
      (cornerFunctorCompRestrictScalarsIso P Λ β ν)

section Reciprocity

variable {P Λ β ν}
  {M : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree) (Λ := Λ) β).Corner}
  {N : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner}

/-- Frobenius reciprocity evaluates a map on the tensors `e(β,ν) ⊗ m`, read in the
original module by the restriction inclusion. This is not a simp lemma: simplification
unfolds the composite restriction functor in its left-hand side. -/
theorem restrictionInclusion_inductionAdjunction_homEquiv_apply
    (f : (inductionFunctor P Λ β ν).obj M ⟶ N) (m : M) :
    restrictionInclusion P Λ β ν N ((inductionAdjunction P Λ β ν).homEquiv M N f m) =
      f (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) 1 m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply, ModuleCat.comp_apply,
    restrictionInclusion_cornerFunctorCompRestrictScalarsIso_hom_app_apply]
  exact IsIdempotentElem.Induction.coe_adjunction_homEquiv_apply _ _ f m

/-- The inverse of Frobenius reciprocity extends `g : M → e(β,ν)N` by left multiplication
on the tensor factor. This is not a simp lemma, for the same reason as the forward formula. -/
theorem inductionAdjunction_homEquiv_symm_apply_tmul
    (g : M ⟶ (restriction P Λ β ν).obj N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    ((inductionAdjunction P Λ β ν).homEquiv M N).symm g
        (IsIdempotentElem.Induction.tmul
          (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
          (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) b m) =
      b • restrictionInclusion P Λ β ν N (g m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    IsIdempotentElem.Induction.adjunction_homEquiv_symm_apply_tmul, ModuleCat.comp_apply,
    coe_cornerFunctorCompRestrictScalarsIso_inv_app_apply]

end Reciprocity

/-! ### Graded induction -/

section Graded

open GradedModuleCat

variable [Fact P.IsHomogeneous]

/-- **Graded cyclotomic induction** `R^Λ(β + ν)e(β,ν) ⊗_{R^Λ(β)} -` for homogeneous parameters,
the tensor `b e(β,ν) ⊗ m` of homogeneous elements having degree `|b| + |m|`. For
`ν = Finsupp.single i 1` this is the graded functor `Fᵢ`, with no shift. -/
abbrev gradedInductionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)) :=
  (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedInductionFunctor
    (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)
    (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)

/-- **Graded Frobenius reciprocity** for cyclotomic induction and unshifted graded restriction:
degree-zero maps `Ind M → N` correspond to degree-zero maps `M → e(β,ν)N`. -/
def gradedInductionAdjunction :
    gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⊣ gradedRestriction P Λ β ν :=
  (IsIdempotentElem.gradedInductionAdjunction _ _ _ _).ofNatIsoRight
    (gradedCornerFunctorCompRestrictScalarsIso P Λ β ν)

section Reciprocity

variable {P Λ β ν}
  {M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β)}
  {N : GradedModuleCat.{max u₁ u₂ v}
    (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))}

/-- Graded Frobenius reciprocity evaluates a map on the tensors `e(β,ν) ⊗ m`, read in the
original module by the restriction inclusion. This is not a simp lemma: simplification
unfolds the composite restriction functor in its left-hand side. -/
theorem gradedRestrictionInclusion_gradedInductionAdjunction_homEquiv_apply
    (f : (gradedInductionFunctor P Λ β ν).obj M ⟶ N) (m : M) :
    gradedRestrictionInclusion P Λ β ν N
        (((gradedInductionAdjunction P Λ β ν).homEquiv M N f).hom m) =
      f.hom (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) 1 m) := by
  rw [gradedInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply, GradedModuleCat.hom_comp,
    LinearMap.comp_apply,
    gradedRestrictionInclusion_gradedCornerFunctorCompRestrictScalarsIso_hom_app_apply]
  exact IsIdempotentElem.coe_gradedInductionAdjunction_homEquiv_apply _ _ _ _ f m

/-- The inverse of graded Frobenius reciprocity extends `g : M → e(β,ν)N` by left
multiplication on the tensor factor. This is not a simp lemma, for the same reason as the
forward formula. -/
theorem gradedInductionAdjunction_homEquiv_symm_apply_tmul
    (g : M ⟶ (gradedRestriction P Λ β ν).obj N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    (((gradedInductionAdjunction P Λ β ν).homEquiv M N).symm g).hom
        (IsIdempotentElem.Induction.tmul
          (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
          (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) b m) =
      b • gradedRestrictionInclusion P Λ β ν N (g.hom m) := by
  rw [gradedInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    IsIdempotentElem.gradedInductionAdjunction_homEquiv_symm_apply_tmul, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, coe_gradedCornerFunctorCompRestrictScalarsIso_inv_app_apply]

end Reciprocity

end Graded

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
