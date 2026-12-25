/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction

/-!
# Divided-power induction of sequence projectives

Divided-power induction sends the sequence projective `R^Λ(β)e(j)` to the left ideal
of the concatenated idempotent `e(j) ⊗ e(i^(m))`. For homogeneous parameters normalized
induction is degree-preservingly isomorphic to this ideal shifted up by `dᵢ choose(m,2)`.
This identifies `Fᵢ^(m)` applied to a sequence projective `R^Λ(β)e(j)` with the projective
of the word `j i^(m)`. The maps are multiplication on tensors
and insertion of the source idempotent in the inverse direction.

All results hold over arbitrary commutative coefficient rings, including zero cyclotomic
blocks. No exactness or projectivity of the induction bimodule is assumed.

The divided-power comparisons follow the ordinary sequence-induction models
`inductionSequenceEquiv` and `gradedInductionSequenceIso` in
`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the divided-power functors.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for divided-power projectives and their normalization.
-/

public section

open Sym (content)

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {β : I →₀ ℕ}
  {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)

include hj in
/-- The scalar map for divided-power induction sends a sequence idempotent to its
concatenation with the final divided-power idempotent. -/
theorem val_contentDividedPowerInductionMap_compress_mkAlgHom_e :
    (contentDividedPowerInductionMap P Λ β i m
      ((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
        (mkAlgHom (e (P := P) j)))).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
        (β + Finsupp.single i m)).compress
        (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
          (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))) := by
  rw [val_contentDividedPowerInductionMap_apply, val_dividedPowerInitialBlockMap_apply,
    val_compress_mkAlgHom_e hj, concat_mkAlgHom_tmul,
    IsIdempotentElem.compressAlgHom_apply]

/-- **Divided-power induction of a sequence projective.** Appending the divided-power
idempotent to `j` gives the idempotent generating the induced left ideal. -/
def dividedPowerInductionSequenceEquiv :
    (dividedPowerInductionFunctor P Λ β i m).obj
      (ModuleCat.of _ (Ideal.span
        {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree) (Λ := Λ) β).Corner)) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner]
      (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
        (β + Finsupp.single i m)).compress
        (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
          (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) :=
  IsIdempotentElem.Induction.spanSingletonEquivOfEq _ _
    (isIdempotentElem_compress_mkAlgHom_e β j)
    (val_contentDividedPowerInductionMap_compress_mkAlgHom_e hj i m)

/-- On tensors the comparison multiplies by the initial-block image. -/
@[simp]
theorem coe_dividedPowerInductionSequenceEquiv_tmul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
      (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span
      {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
        (mkAlgHom (e (P := P) j)))} :
      Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner)) :
    (dividedPowerInductionSequenceEquiv hj i m
      (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentDividedPowerInductionMap P Λ β i m x.val).val :=
  IsIdempotentElem.Induction.coe_spanSingletonEquivOfEq_tmul _ _ _ _ b x

/-- The inverse inserts the source sequence idempotent into the second tensor factor. -/
@[simp]
theorem dividedPowerInductionSequenceEquiv_symm_apply
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress
      (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
        (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))))} :
      Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
        (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).Corner)) :
    (dividedPowerInductionSequenceEquiv hj i m).symm y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) :=
  IsIdempotentElem.Induction.spanSingletonEquivOfEq_symm_apply _ _ _ _ y

/-- The source generator is sent to the appended divided-power generator. -/
@[simp high]
theorem coe_dividedPowerInductionSequenceEquiv_tmul_spanSingletonGenerator
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
      (β + Finsupp.single i m)).Corner) :
    (dividedPowerInductionSequenceEquiv hj i m
      (IsIdempotentElem.Induction.tmul _ _ b (spanSingletonGenerator _)) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
        (β + Finsupp.single i m)).compress
        (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
          (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))) := by
  rw [coe_dividedPowerInductionSequenceEquiv_tmul, coe_spanSingletonGenerator,
    val_contentDividedPowerInductionMap_compress_mkAlgHom_e hj]

/-- Appending a divided-power idempotent to a sequence idempotent has degree zero. -/
theorem compress_concat_e_dividedPowerIdempotent_mem_contentGradedPiece :
    (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress
      (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
        (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))) ∈
      contentGradedPiece P Λ (β + Finsupp.single i m) 0 := by
  have h := QuiverHeckeAlgebra.concat_tmul_mem_gradedPiece
    (e_mem_gradedPiece P j) (dividedPowerIdempotent_mem_gradedPiece P (Finsupp.single i m).degree i)
  simpa only [IsIdempotentElem.compressAlgHom_apply, add_zero] using
    compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ
      (β + Finsupp.single i m) (mkAlgHom_mem_gradedPiece h)

variable [Fact P.IsHomogeneous]

/-- **Graded divided-power induction of a sequence projective.** The ideal of the
concatenated idempotent is shifted up by `dᵢ choose(m,2)`, exactly the normalization
of the appended divided-power projective. -/
def gradedDividedPowerInductionSequenceIso :
    (gradedDividedPowerInductionFunctor P Λ β i m).obj
      (GradedModuleCat.ofIdeal (contentGradedPiece P Λ β)
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))})
        (Ideal.isHomogeneous_span_singleton _
          ⟨0, compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j⟩)) ≅
      (GradedModuleCat.ofIdeal (contentGradedPiece P Λ (β + Finsupp.single i m))
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
          (β + Finsupp.single i m)).compress
          (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
            (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))))})
        (Ideal.isHomogeneous_span_singleton _
          ⟨0, compress_concat_e_dividedPowerIdempotent_mem_contentGradedPiece i m⟩)).shiftObj
          ((A.symmetrizer i : ℤ) * m.choose 2) :=
  (GradedModuleCat.shiftFunctor ((A.symmetrizer i : ℤ) * m.choose 2)).mapIso
    (IsIdempotentElem.gradedInductionSpanSingletonIso _ _ _ _
      (isIdempotentElem_compress_mkAlgHom_e β j)
      (compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j)
      (val_contentDividedPowerInductionMap_compress_mkAlgHom_e hj i m))

/-- On tensors the comparison multiplies by the initial-block image. -/
@[simp]
theorem coe_gradedDividedPowerInductionSequenceIso_hom_hom_tmul
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
      (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span
      {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
        (mkAlgHom (e (P := P) j)))} :
      Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner)) :
    dsimp% only [Functor.comp_obj, GradedModuleCat.shiftFunctor_obj]
      ((gradedDividedPowerInductionSequenceIso hj i m).hom.hom
      (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentDividedPowerInductionMap P Λ β i m x.val).val :=
  IsIdempotentElem.coe_gradedInductionSpanSingletonIso_hom_tmul _ _ _ _ _ _ _ b x

/-- The inverse inserts the source sequence idempotent into the second tensor factor. -/
@[simp]
theorem gradedDividedPowerInductionSequenceIso_inv_hom_apply
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress
      (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
        (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))))} :
      Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
        (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).Corner)) :
    dsimp% only [Functor.comp_obj, GradedModuleCat.shiftFunctor_obj]
      (gradedDividedPowerInductionSequenceIso hj i m).inv.hom y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) :=
  IsIdempotentElem.gradedInductionSpanSingletonIso_inv_apply _ _ _ _ _ _ _ y

/-- The source generator is sent to the appended divided-power generator. -/
@[simp high]
theorem coe_gradedDividedPowerInductionSequenceIso_hom_hom_tmul_spanSingletonGenerator
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
      (β + Finsupp.single i m)).Corner) :
    dsimp% only [Functor.comp_obj, GradedModuleCat.shiftFunctor_obj]
      ((gradedDividedPowerInductionSequenceIso hj i m).hom.hom
      (IsIdempotentElem.Induction.tmul _ _ b (spanSingletonGenerator _)) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
        (β + Finsupp.single i m)).compress
        (mkAlgHom (QuiverHeckeAlgebra.concat P β.degree (Finsupp.single i m).degree
          (e j ⊗ₜ[k] dividedPowerIdempotent P (Finsupp.single i m).degree i))) := by
  rw [coe_gradedDividedPowerInductionSequenceIso_hom_hom_tmul, coe_spanSingletonGenerator,
    val_contentDividedPowerInductionMap_compress_mkAlgHom_e hj]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
