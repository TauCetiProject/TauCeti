/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction.GradedDimension
public import TauCeti.RepresentationTheory.KLR.Content.Character
public import TauCeti.RepresentationTheory.KLR.Content.Induction.Graded
public import TauCeti.RepresentationTheory.KLR.QuantumShuffle

/-!
# Characters of induction products

Let `k` be a field, let the parameters of the quiver Hecke algebras be homogeneous, so that the
fixed-content algebras `R(β)` are graded, and let `M` and `N` be finite-dimensional graded modules
over `R(β)` and `R(ν)`. Their induction product `M ∘ N = Ind_{β,ν} (M ⊠ N)` is a
finite-dimensional graded `R(β + ν)`-module. This file proves that its character is the quantum
shuffle product of the characters of `M` and `N`:

`ch (M ∘ N) = ch M ∘ ch N`.

The ideal `R(β + ν) e(β, ν)` is a free right `R(β) ⊗ R(ν)`-module on the shuffle crossings
`ψ_u e(β, ν)`. For a sequence `q` of length `n + m` and a shuffle `u`, the idempotent `e(q)` moves
through `ψ_u` to `e(q ∘ u)`, so `e(q)(M ∘ N)` is the sum over `u` of the spaces
`ψ_u ⊗ e(i)M ⊗ e(j)N` with `ij = q ∘ u`, placed in degrees shifted by the degree of `ψ_u e(ij)`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.inductionProductBaseFinite`: the induction product of graded
  modules that are finite over the base ring.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.smulGradedDimension_gradedInductionObj`: the graded
  dimension of `e(q) Ind_{β,ν} N`, for a finite-dimensional graded `R(β) ⊗ R(ν)`-module `N`.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentCharacter_inductionProductBaseFinite`: the character of
  an induction product is the quantum shuffle product of the characters.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, Lemma 2.20.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial TauCeti.GradedModuleCat
open scoped TensorProduct TauCeti.OuterGrading

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I]
  {A : SymmetrizableDatum I} {n m : ℕ} {β ν : I →₀ ℕ}

section CommRing

variable [CommRing k] {P : Parameters A k}

variable [Fact P.IsHomogeneous]

/-- The induction product `M ∘ N` of graded modules that are finite over the base ring, as a graded
module that is finite over the base ring. -/
abbrev inductionProductBaseFinite
    (M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) β)).FullSubcategory)
    (N : (gradedBaseFiniteModules (contentGradedPiece P (n := m) ν)).FullSubcategory) :
    (gradedBaseFiniteModules (contentGradedPiece P (n := n + m) (β + ν))).FullSubcategory :=
  ⟨inductionProduct M.obj N.obj, gradedBaseFiniteModules_iff.2 inferInstance⟩

/-- The graded module underlying `inductionProductBaseFinite M N` is the induction product. -/
@[simp]
theorem inductionProductBaseFinite_obj
    (M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) β)).FullSubcategory)
    (N : (gradedBaseFiniteModules (contentGradedPiece P (n := m) ν)).FullSubcategory) :
    (inductionProductBaseFinite M N).obj = inductionProduct M.obj N.obj := (rfl)

end CommRing

variable [Field k] {P : Parameters A k} [Fact P.IsHomogeneous]

open scoped Classical in
/-- **The graded dimension of `e(q) Ind_{β,ν} N`**, for a finite-dimensional graded
`R(β) ⊗ R(ν)`-module `N` and a sequence `q` of length `n + m`: it is the sum over the
`(n, m)`-shuffles `u` of `q^(deg(u, q ∘ u))` times the graded dimension of `(e(i) ⊗ e(j)) N`, where
`ij = q ∘ u`. -/
theorem smulGradedDimension_gradedInductionObj
    (N : GradedModuleCat.{v} (contentTensorGrading P n m β ν))
    [Module.Finite k N] (q : Fin (n + m) → I) :
    (gradedInductionObj N).smulGradedDimension
        ((isIdempotentElem_contentIdempotent (P := P) (β + ν)).compress (e q)) =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        T (A.permutationDegree u.val (q ∘ u.val)) * N.smulGradedDimension
          ((isIdempotentElem_contentIdempotent (P := P) β).compress
              (e (q ∘ u.val ∘ Fin.castAdd m)) ⊗ₜ[k]
            (isIdempotentElem_contentIdempotent (P := P) ν).compress
              (e (q ∘ u.val ∘ Fin.natAdd n))) := by
  simp only [gradedInductionObj_def]
  -- The idempotent `e(q)` has degree zero.
  refine Eq.trans ?_ (Finset.sum_congr rfl fun u _ ↦ congrArg (T · * _) (sub_zero _))
  refine (isIdempotentElem_contentConcatIdempotent P n m β ν).smulGradedDimension_gradedInductionObj
    _ _ _ (inductionBimoduleShuffleBasis P β ν (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u)) N
    (compress_e_mem_contentGradedPiece P _ q) (fun u ↦ ?_) (fun u ↦ ?_)
  · refine Subtype.ext ?_
    rw [val_compress_mul_corner, IsIdempotentElem.Corner.val_mul,
      val_val_inductionBimoduleShuffleBasis, e_mul_psi_prod_mul_concatIdempotent,
      CoxeterSystem.wordProd_reducedWord]
    exact congrArg (_ * ·) (val_val_contentConcat_compress_e_tmul_compress_e (q ∘ u.val)).symm
  · rw [mem_contentGradedPiece_iff, IsIdempotentElem.Corner.val_mul,
      val_val_inductionBimoduleShuffleBasis]
    have h := psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece (P := P) (β := β) (ν := ν)
      ((permCoxeterSystem (n + m)).isReduced_reducedWord u.val) (q ∘ u.val)
    rw [CoxeterSystem.wordProd_reducedWord,
      ← val_val_contentConcat_compress_e_tmul_compress_e] at h
    exact h

/-- **Khovanov–Lauda's character formula for induction products**: the character of `M ∘ N` is
the quantum shuffle product of the characters of `M` and `N`. -/
theorem contentCharacter_inductionProductBaseFinite
    (M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) β)).FullSubcategory)
    (N : (gradedBaseFiniteModules (contentGradedPiece P (n := m) ν)).FullSubcategory) :
    contentCharacter P (β + ν) (LaurentK0.of.{max u₁ u₂}
        (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n + m) (β + ν)))
        (inductionProductBaseFinite M N)) =
      A.quantumShuffle n m
        (contentCharacter P β (LaurentK0.of.{max u₁ u₂}
          (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) β)) M))
        (contentCharacter P ν (LaurentK0.of.{max u₁ u₂}
          (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := m) ν)) N)) := by
  funext q
  simp only [contentCharacter_of_apply, SymmetrizableDatum.quantumShuffle_apply,
    inductionProduct_def, smulGradedDimension_gradedInductionObj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smulGradedDimension_outerTensorObj _ _ (compress_e_mem_contentGradedPiece P _ _)
    (compress_e_mem_contentGradedPiece P _ _)]

end TauCeti.KLR.QuiverHeckeAlgebra
