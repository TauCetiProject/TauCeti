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

Induction sends sequence projectives to sequence projectives. The induction map sends the
compressed idempotent `e(j)` of a sequence of content `β` to `e(j) ⊗ 1`, the sum of the `e(jl)`
over the sequences `l` of content `ν`. For `ν = mαᵢ` this is the single idempotent `e(j iᵐ)`, so
`Ind_{β,mαᵢ} R^Λ(β)e(j) ≅ R^Λ(β + mαᵢ)e(j iᵐ)` (`inductionSequenceEquiv`), graded with no shift
for homogeneous parameters (`gradedInductionSequenceIso`). For `m = 1` this is
`Fᵢ(R^Λ(β)e(j)) ≅ R^Λ(β + αᵢ)e(j i)`, the cyclotomic counterpart of
`TauCeti.KLR.QuiverHeckeAlgebra.inductionSequenceEquiv`: by induction on the length of `j`,
`R^Λ(β)e(j)` is obtained from `R^Λ(0)` by applying the functors `F_{j₁}, …, F_{jₙ}` in turn.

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

/-! ### Induction of sequence projectives -/

section Projectives

open QuiverHeckeAlgebra

variable {P Λ β ν} {n m : ℕ}

/-- The induction map sends the compressed sequence idempotent `e(j)` of content `β` to the sum
of the `e(jl)` over the sequences `l` of content `ν`, that is to `e(j) ⊗ 1` in `R^Λ(β + ν)`. -/
theorem val_contentInductionMap_compress_mkAlgHom_e {j : Fin n → I} (hj : content j = β) :
    (contentInductionMap P Λ n m β ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + ν)).compress
        (∑ l : Fin m → I with content l = ν, mkAlgHom (e (P := P) (Fin.append j l))) := by
  rw [val_contentInductionMap_apply, IsIdempotentElem.compressAlgHom_apply,
    val_contentInitialBlockMap_apply, val_compress_mkAlgHom_e hj, ← concat_tmul]
  congr 1
  rw [contentIdempotent_def, TensorProduct.tmul_sum, map_sum]
  simp only [concat_mkAlgHom_e_tmul_e]

/-- The induction map along `mα_i` sends the compressed sequence idempotent `e(j)` of content
`β` to the compressed idempotent `e(j iᵐ)` of the extended sequence. -/
theorem val_contentInductionMap_single_compress_mkAlgHom_e {j : Fin n → I} (hj : content j = β)
    (i : I) (m : ℕ) :
    (contentInductionMap P Λ n (Finsupp.single i m).degree β (Finsupp.single i m)
        ((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + Finsupp.single i m)).compress
        (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))) := by
  rw [val_contentInductionMap_apply, IsIdempotentElem.compressAlgHom_apply,
    val_contentInitialBlockMap_apply, val_compress_mkAlgHom_e hj, ← concat_tmul]
  congr 1
  rw [contentIdempotent_single_of_eq i (Finsupp.degree_single i m).symm, concat_mkAlgHom_e_tmul_e]

/-- **`Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)`.** For a sequence `j` of content `β`, cyclotomic induction
along `mαᵢ` sends the projective `R^Λ(β)e(j)` to the projective `R^Λ(β + mαᵢ)e(j iᵐ)` of the
sequence extended by `m` strands of colour `i`, by `b ⊗ x ↦ b x`. For `m = 1` this is
`Fᵢ(R^Λ(β)e(j)) ≅ R^Λ(β + αᵢ)e(j i)`. -/
def inductionSequenceEquiv {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ) :
    IsIdempotentElem.Induction
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree (Finsupp.single i m).degree β
          (Finsupp.single i m))
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
          (Finsupp.single i m)))
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))}) ≃ₗ[
          (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
            (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
            (β + Finsupp.single i m)).Corner]
      (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
          (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) :=
  (IsIdempotentElem.Induction.spanSingletonEquiv _ _
    (isIdempotentElem_compress_mkAlgHom_e β j)).trans
      (LinearEquiv.ofEq _ _ (congrArg (fun x ↦ Ideal.span {x})
        (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)))

/-- `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)` sends `b ⊗ x` to `b` times the image of `x`. -/
@[simp]
theorem coe_inductionSequenceEquiv_tmul {j : Fin β.degree → I} (hj : content j = β) (i : I)
    (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
      (mkAlgHom (e (P := P) j)))} : Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner)) :
    (inductionSequenceEquiv hj i m (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
        (Finsupp.single i m) x.val).val := by
  rw [inductionSequenceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    IsIdempotentElem.Induction.coe_spanSingletonEquiv_tmul]
  rfl

/-- `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)` sends `b ⊗ e(j)` to `b e(j iᵐ)`. Its priority is above that of
`coe_inductionSequenceEquiv_tmul`, so `simp` evaluates the generator all the way to `b e(j iᵐ)`. -/
@[simp high]
theorem coe_inductionSequenceEquiv_tmul_spanSingletonGenerator {j : Fin β.degree → I}
    (hj : content j = β) (i : I) (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner) :
    (inductionSequenceEquiv hj i m
        (IsIdempotentElem.Induction.tmul _ _ b (spanSingletonGenerator _)) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + Finsupp.single i m)).compress
        (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))) := by
  rw [inductionSequenceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    IsIdempotentElem.Induction.coe_spanSingletonEquiv_tmul, coe_spanSingletonGenerator]
  exact congrArg (b * ·) (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- The inverse of `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)` sends `y` to `y ⊗ e(j)`. -/
@[simp]
theorem inductionSequenceEquiv_symm_apply {j : Fin β.degree → I} (hj : content j = β) (i : I)
    (m : ℕ)
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner)) :
    (inductionSequenceEquiv hj i m).symm y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) := by
  rw [inductionSequenceEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    IsIdempotentElem.Induction.spanSingletonEquiv_symm_apply, LinearEquiv.coe_ofEq_apply]

/-- **Graded `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)`.** For homogeneous parameters and a sequence `j` of
content `β`, graded cyclotomic induction along `mαᵢ` sends the graded projective `R^Λ(β)e(j)` to
the graded projective `R^Λ(β + mαᵢ)e(j iᵐ)`, with no shift. For `m = 1` this is the graded
`Fᵢ(R^Λ(β)e(j)) ≅ R^Λ(β + αᵢ)e(j i)`, the step `[R^Λ(β + αᵢ)e(j i)] = [Fᵢ][R^Λ(β)e(j)]` on
classes of projectives. -/
def gradedInductionSequenceIso [Fact P.IsHomogeneous] {j : Fin β.degree → I}
    (hj : content j = β) (i : I) (m : ℕ) :
    (gradedInductionFunctor.{u₁, u₂, max u₁ u₂} P Λ β (Finsupp.single i m)).obj
        (GradedModuleCat.ofIdeal (contentGradedPiece P Λ β)
          (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
            (mkAlgHom (e (P := P) j)))})
          (Ideal.isHomogeneous_span_singleton _
            ⟨0, compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j⟩)) ≅
      GradedModuleCat.ofIdeal (contentGradedPiece P Λ (β + Finsupp.single i m))
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
          (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))})
        (Ideal.isHomogeneous_span_singleton _
          ⟨0, compress_mkAlgHom_e_mem_contentGradedPiece P Λ _ _⟩) :=
  IsIdempotentElem.gradedInductionObjSpanSingletonIso _ _ _ _
    (isIdempotentElem_compress_mkAlgHom_e β j) (compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j)
    (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- Graded `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)` sends `b ⊗ x` to `b` times the image of `x`. -/
@[simp]
theorem coe_gradedInductionSequenceIso_hom_hom_tmul [Fact P.IsHomogeneous]
    {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
      (mkAlgHom (e (P := P) j)))} : Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner)) :
    ((gradedInductionSequenceIso hj i m).hom.hom (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
        (Finsupp.single i m) x.val).val :=
  IsIdempotentElem.coe_gradedInductionObjSpanSingletonIso_hom_tmul _ _ _ _ _ _ _ b x

/-- The inverse of graded `Ind_{β,mαᵢ} P(j) ≅ P(j iᵐ)` sends `y` to `y ⊗ e(j)`. -/
@[simp]
theorem gradedInductionSequenceIso_inv_hom_apply [Fact P.IsHomogeneous]
    {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner)) :
    (gradedInductionSequenceIso hj i m).inv.hom y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) :=
  IsIdempotentElem.gradedInductionObjSpanSingletonIso_inv_hom_apply _ _ _ _ _ _ _ y

end Projectives

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
