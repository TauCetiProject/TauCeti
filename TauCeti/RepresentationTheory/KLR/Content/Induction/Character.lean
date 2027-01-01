/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Character
public import TauCeti.RepresentationTheory.KLR.Content.Induction.Graded
public import TauCeti.RepresentationTheory.KLR.QuantumShuffle

/-!
# Characters of induction products

Let `k` be a field, and let `M` and `N` be finite-dimensional graded modules over the fixed-content
quiver Hecke algebras `R(β)` and `R(ν)`. Their induction product `M ∘ N = Ind_{β,ν} (M ⊠ N)` is a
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
open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I]
  {A : SymmetrizableDatum I} {n m : ℕ} {β ν : I →₀ ℕ}

section CommRing

variable [CommRing k] {P : Parameters A k}

/-- Concatenation sends `e(i) ⊗ e(j)`, taken in `R(β) ⊗ R(ν)`, to `e(β, ν) e(ij)`, for sequences `i`
and `j` of any content. Here `ij` is given by its two blocks. -/
private theorem val_val_contentConcat_compress_e_tmul_compress_e (q : Fin (n + m) → I) :
    (contentConcat P n m β ν
      ((isIdempotentElem_contentIdempotent (P := P) β).compress (e (q ∘ Fin.castAdd m)) ⊗ₜ[k]
        (isIdempotentElem_contentIdempotent (P := P) ν).compress
          (e (q ∘ Fin.natAdd n)))).val.val = concatIdempotent P n m β ν * e q := by
  rw [val_val_contentConcat_tmul, val_compress_contentIdempotent, val_compress_contentIdempotent,
    ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, ← concatIdempotent_def,
    concat_e_comp_castAdd_tmul_e_comp_natAdd]

/-- The sequence idempotent `e(q)` moves through a shuffle crossing `ψ_ω e(β, ν)`. -/
private theorem e_mul_psi_prod_mul_concatIdempotent (ω : List (Fin (n + m - 1)))
    (q : Fin (n + m) → I) :
    e q * ((ω.map psi).prod * concatIdempotent P n m β ν) =
      (ω.map psi).prod * concatIdempotent P n m β ν *
        (concatIdempotent P n m β ν * e (q ∘ (permCoxeterSystem (n + m)).wordProd ω)) := by
  rw [← mul_assoc, e_mul_psi_prod_wordProd, mul_assoc,
    ← (commute_concatIdempotent_e P n m β ν _).eq, mul_assoc,
    ← mul_assoc (concatIdempotent P n m β ν), (isIdempotentElem_concatIdempotent P n m β ν).eq]

/-- The crossing `ψ_ω e(β, ν) e(q)` of a reduced word `ω` is homogeneous, of the degree of the
permutation of `ω` at the colours `q`. -/
private theorem psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece
    {ω : List (Fin (n + m - 1))} (hω : (permCoxeterSystem (n + m)).IsReduced ω)
    (q : Fin (n + m) → I) :
    (ω.map psi).prod * concatIdempotent P n m β ν * (concatIdempotent P n m β ν * e q) ∈
      gradedPiece P (n + m) (A.permutationDegree ((permCoxeterSystem (n + m)).wordProd ω) q) := by
  rw [mul_assoc, ← mul_assoc (concatIdempotent P n m β ν),
    (isIdempotentElem_concatIdempotent P n m β ν).eq, ← A.wordDegree_eq_permutationDegree ω hω]
  have h := psi_prod_mul_e_mem_gradedPiece P ω q
  rw [← Fin.append_castAdd_natAdd (f := q)] at h ⊢
  rw [concatIdempotent_mul_e_append]
  split_ifs
  · exact h
  · simp

variable [Fact P.IsHomogeneous]

/-- The induction product `M ∘ N` of graded modules that are finite over the base ring, as a graded
module that is finite over the base ring. -/
abbrev inductionProductBaseFinite
    (M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) β)).FullSubcategory)
    (N : (gradedBaseFiniteModules (contentGradedPiece P (n := m) ν)).FullSubcategory) :
    (gradedBaseFiniteModules (contentGradedPiece P (n := n + m) (β + ν))).FullSubcategory :=
  ⟨inductionProduct M.obj N.obj, gradedBaseFiniteModules_iff.2 inferInstance⟩

end CommRing

variable [Field k] {P : Parameters A k} [Fact P.IsHomogeneous]

open scoped Classical in
/-- **The graded dimension of `e(q) Ind_{β,ν} N`**, for a finite-dimensional graded
`R(β) ⊗ R(ν)`-module `N` and a sequence `q` of length `n + m`: it is the sum over the
`(n, m)`-shuffles `u` of `q^(deg(u, q ∘ u))` times the graded dimension of `(e(i) ⊗ e(j)) N`, where
`ij = q ∘ u`. -/
theorem smulGradedDimension_gradedInductionObj
    (N : GradedModuleCat.{v}
      (outerGrading (contentGradedPiece P (n := n) β) (contentGradedPiece P (n := m) ν)))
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
  refine (isIdempotentElem_contentConcatIdempotent P n m β ν).smulGradedDimension_gradedInductionObj
    _ _ _ (inductionBimoduleShuffleBasis P β ν (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u)) N
    (compress_e_mem_contentGradedPiece P _ q) (fun u ↦ ?_) (fun u ↦ ?_)
  · refine Subtype.ext ?_
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul,
      val_compress_contentIdempotent,
      ((isMulCentral_contentIdempotent (β + ν)).comm (e q)).eq, mul_assoc,
      IsIdempotentElem.mul_corner_val,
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
  rw [contentCharacter_of_apply, SymmetrizableDatum.quantumShuffle_apply]
  refine (smulGradedDimension_gradedInductionObj _ q).trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [contentCharacter_of_apply, contentCharacter_of_apply, smulGradedDimension_outerTensorObj _ _
    (compress_e_mem_contentGradedPiece P _ _) (compress_e_mem_contentGradedPiece P _ _)]

end TauCeti.KLR.QuiverHeckeAlgebra
