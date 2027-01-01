/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction.GradedDimension
public import TauCeti.Algebra.Category.GradedModuleCat.OuterTensor
public import TauCeti.RepresentationTheory.KLR.Concatenation.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Induction.Exact

/-!
# Graded induction for fixed-content quiver Hecke algebras

Let the parameters of the quiver Hecke algebras be homogeneous, so that the fixed-content algebras
`R(β)` are graded. For contents `β` of height `n` and `ν` of height `m`, the idempotent `e(β, ν)`
of `R(β + ν)` has degree zero and concatenation `ι : R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)`
preserves total degree. Hence the induced module `R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N` of a graded
`R(β) ⊗ R(ν)`-module `N` is a graded `R(β + ν)`-module, in which `b ⊗ n` has degree `|b| + |n|`.
For graded modules `M` over `R(β)` and `N` over `R(ν)`, inducing the outer tensor product `M ⊠ N`
gives the induction product `M ∘ N`.

The tensor product `R(β) ⊗ R(ν)` has its ordinary multiplication; no Koszul signs occur. The colour
set is finite, as for the ungraded functor `TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentTensorGrading`: the total-degree grading of `R(β) ⊗ R(ν)`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionObj`: the graded induced module `Ind_{β,ν} N`.
* `TauCeti.KLR.QuiverHeckeAlgebra.inductionProduct`: the induction product `M ∘ N`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcat_mem_grading`: concatenation of fixed-content
  algebras preserves degrees.
* `TauCeti.KLR.QuiverHeckeAlgebra.psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece`: the degree
  of a crossing `ψ_ω e(β, ν) e(q)` for a reduced word `ω`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6.
-/

public section

noncomputable section

open TauCeti.GradedModuleCat
open scoped TensorProduct TauCeti.OuterGrading

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ v w

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n m : ℕ) (β ν : I →₀ ℕ)

/-- The idempotent `e(β, ν)` has degree zero. -/
theorem concatIdempotent_mem_gradedPiece :
    concatIdempotent P n m β ν ∈ gradedPiece P (n + m) 0 := by
  rw [concatIdempotent_def]
  simpa using concat_tmul_mem_gradedPiece (contentIdempotent_mem_gradedPiece P β)
    (contentIdempotent_mem_gradedPiece P ν)

/-- The idempotent `e(β, ν)` has degree zero in `R(β + ν)`. -/
theorem contentConcatIdempotent_mem_contentGradedPiece :
    contentConcatIdempotent P n m β ν ∈ contentGradedPiece P (β + ν) 0 := by
  rw [mem_contentGradedPiece_iff, val_contentConcatIdempotent]
  exact concatIdempotent_mem_gradedPiece P n m β ν

section Crossings

variable {P n m β ν}

/-- The sequence idempotent `e(q)` moves through a shuffle crossing `ψ_ω e(β, ν)`. -/
theorem e_mul_psi_prod_mul_concatIdempotent (ω : List (Fin (n + m - 1)))
    (q : Fin (n + m) → I) :
    e q * ((ω.map psi).prod * concatIdempotent P n m β ν) =
      (ω.map psi).prod * concatIdempotent P n m β ν *
        (concatIdempotent P n m β ν * e (q ∘ (permCoxeterSystem (n + m)).wordProd ω)) := by
  rw [← mul_assoc, e_mul_psi_prod_wordProd, mul_assoc,
    ← (commute_concatIdempotent_e P n m β ν _).eq, mul_assoc,
    ← mul_assoc (concatIdempotent P n m β ν), (isIdempotentElem_concatIdempotent P n m β ν).eq]

/-- The crossing `ψ_ω e(β, ν) e(q)` of a reduced word `ω` is homogeneous, of the degree of the
permutation of `ω` at the colours `q`. -/
theorem psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece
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

end Crossings

variable [Fact P.IsHomogeneous]

/-- The total-degree grading of `R(β) ⊗ R(ν)`. -/
-- The semiring structures of the factors are taken from their ring structures, since that is the
-- grading over which outer tensor products of graded modules are formed; instance search finds
-- others, which agree with these only after unfolding. The type is left to be inferred for the
-- same reason.
abbrev contentTensorGrading :=
  @outerGrading k _ _ _ _ Ring.toSemiring Ring.toSemiring _ _ _ _ (contentGradedPiece P (n := n) β)
    (contentGradedPiece P (n := m) ν) _ _

variable {P n m β ν} in
/-- The tensor `x ⊗ y` of elements of `R(β)` and `R(ν)` of degrees `p` and `q` has degree
`p + q`. -/
theorem tmul_mem_contentTensorGrading {p q : ℤ}
    {x : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner}
    {y : (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner}
    (hx : x ∈ contentGradedPiece P β p) (hy : y ∈ contentGradedPiece P ν q) :
    x ⊗ₜ[k] y ∈ contentTensorGrading P n m β ν (p + q) :=
  InternalGrading.tmul_mem_tensorProduct_ofDecomposition _ _ hx hy

variable {n m β ν} in
/-- **Concatenation of fixed-content algebras is graded**: `ι : R(β) ⊗ R(ν) → R(β + ν)` preserves
total degree. -/
theorem contentConcat_mem_grading ⦃d : ℤ⦄
    ⦃z : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner⦄
    (hz : z ∈ contentTensorGrading P n m β ν d) :
    contentConcat P n m β ν z ∈ (isIdempotentElem_contentConcatIdempotent P n m β ν).grading
      (contentGradedPiece P (β + ν)) d := by
  refine InternalGrading.tensorProduct_piece_le_of_add_eq
    (C := ((isIdempotentElem_contentConcatIdempotent P n m β ν).grading
      (contentGradedPiece P (β + ν)) d).comap (contentConcat P n m β ν).toLinearMap) _ _
    (fun p q hpq x hx y hy ↦ ?_) hz
  rw [InternalGrading.ofDecomposition_piece, mem_contentGradedPiece_iff] at hx hy
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, IsIdempotentElem.mem_grading_iff,
    mem_contentGradedPiece_iff, val_val_contentConcat_tmul, ← hpq]
  exact concat_tmul_mem_gradedPiece hx hy

variable {P n m β ν}

/-- **Graded induction** `Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N`, from graded modules
over `R(β) ⊗ R(ν)` to graded modules over `R(β + ν)`. -/
-- This is a definition rather than an abbreviation so that the base ring action on the carrier
-- is found from the graded module, without unfolding the induced module.
def gradedInductionObj (N : GradedModuleCat.{v} (contentTensorGrading P n m β ν)) :
    GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P (n := n + m) (β + ν)) :=
  (isIdempotentElem_contentConcatIdempotent P n m β ν).gradedInductionObj
    (𝒜 := contentTensorGrading P n m β ν)
    (contentConcatIdempotent_mem_contentGradedPiece P n m β ν) (contentConcat P n m β ν)
    (contentConcat_mem_grading P) N

/-- The graded induced module `Ind_{β,ν} N` is the graded module induced along `ι` from the corner
of `e(β, ν)`. -/
theorem gradedInductionObj_def (N : GradedModuleCat.{v} (contentTensorGrading P n m β ν)) :
    gradedInductionObj N =
      (isIdempotentElem_contentConcatIdempotent P n m β ν).gradedInductionObj
        (𝒜 := contentTensorGrading P n m β ν)
        (contentConcatIdempotent_mem_contentGradedPiece P n m β ν) (contentConcat P n m β ν)
        (contentConcat_mem_grading P) N :=
  (rfl)

/-- Graded induction preserves finiteness over the base ring. -/
instance finite_gradedInductionObj (N : GradedModuleCat.{v} (contentTensorGrading P n m β ν))
    [Module.Finite k N] : Module.Finite k (gradedInductionObj N) := by
  rw [gradedInductionObj_def]
  exact IsIdempotentElem.finite_gradedInductionObj _ _ _ _ N

/-- **The induction product** `M ∘ N = Ind_{β,ν} (M ⊠ N)` of a graded `R(β)`-module and a graded
`R(ν)`-module. -/
abbrev inductionProduct (M : GradedModuleCat.{v} (contentGradedPiece P (n := n) β))
    (N : GradedModuleCat.{w} (contentGradedPiece P (n := m) ν)) :
    GradedModuleCat.{max u₁ u₂ v w} (contentGradedPiece P (n := n + m) (β + ν)) :=
  gradedInductionObj (outerTensorObj M N)

/-- The induction product is the graded induction of the outer tensor product. -/
theorem inductionProduct_def (M : GradedModuleCat.{v} (contentGradedPiece P (n := n) β))
    (N : GradedModuleCat.{w} (contentGradedPiece P (n := m) ν)) :
    inductionProduct M N = gradedInductionObj (outerTensorObj M N) := (rfl)

end TauCeti.KLR.QuiverHeckeAlgebra
