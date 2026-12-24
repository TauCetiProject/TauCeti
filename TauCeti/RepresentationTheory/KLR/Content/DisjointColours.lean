/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Induction
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.RingTheory.Idempotents.Corner.TensorProduct

/-!
# Concatenation of quiver Hecke algebras of disjoint contents

Let `β` and `ν` be contents with no colour in common. A sequence of content `β + ν` then knows
which of its strands belong to `β`: those coloured by the support of `β`. If the sequence is a
concatenation `ij` with `i` of content `β` and `j` of content `ν`, these are the first `n` strands.
Hence a crossing word of a nontrivial `(n, m)`-shuffle never leads from one concatenation to
another, and the only shuffle surviving in `e(β, ν) R(β + ν) e(β, ν)` is the identity. This file
concludes that concatenation is an isomorphism of algebras
`R(β) ⊗ R(ν) ≃ e(β, ν) R(β + ν) e(β, ν)`.

For contents sharing a colour surjectivity fails: over a nonzero ring, the polynomial ring
`R(αᵢ) ⊗ R(αᵢ)` in two variables is a proper subalgebra of the nilHecke algebra `R(2αᵢ)` on two
strands, although `e(αᵢ, αᵢ)` is the unit of `R(2αᵢ)`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcatAlgEquiv`: the isomorphism
  `R(β) ⊗ R(ν) ≃ₐ[k] e(β, ν) R(β + ν) e(β, ν)` for contents with disjoint supports.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.eq_of_append_comp_symm_eq`: for disjoint contents, a shuffle is
  determined by the sequence `(ij) ∘ u⁻¹` it carries a concatenation `ij` to.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcat_injective`: `R(β) ⊗ R(ν) → R(β + ν)` is injective
  for all contents.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcat_bijective`: it is onto `e(β, ν) R(β + ν) e(β, ν)`
  for contents with disjoint supports.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16 and §2.6.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] {n m : ℕ} {β ν : I →₀ ℕ}

/-! ### Concatenated sequences of disjoint contents -/

/-- In a concatenation `ij` of sequences of disjoint contents `β` and `ν`, the strands coloured by
the support of `β` are the first `n`. -/
theorem append_mem_support_iff (hβν : Disjoint β.support ν.support) {i : Fin n → I}
    {j : Fin m → I} (hi : content i = β) (hj : content j = ν) (x : Fin (n + m)) :
    Fin.append i j x ∈ β.support ↔ (x : ℕ) < n := by
  subst hi hj
  induction x using Fin.addCases with
  | left x => simp [support_content]
  | right x =>
    have hx : j x ∈ (content j).support := by simp [support_content]
    simpa only [Fin.append_right, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right n x),
      iff_false] using Finset.disjoint_right.mp hβν hx

/-- **A shuffle of disjoint contents is determined by the shuffled sequence.** If the shuffles `u`
and `v` carry concatenations `ij` and `i'j'` of sequences of contents `β` and `ν`, with disjoint
supports, to the same sequence, then `u = v`. -/
theorem eq_of_append_comp_symm_eq (hβν : Disjoint β.support ν.support)
    {u v : Equiv.Perm (Fin (n + m))}
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u)
    (hv : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) v)
    {i i' : Fin n → I} {j j' : Fin m → I} (hi : content i = β) (hj : content j = ν)
    (hi' : content i' = β) (hj' : content j' = ν)
    (h : Fin.append i j ∘ u.symm = Fin.append i' j' ∘ v.symm) : u = v := by
  refine eq_of_isMinimalCosetRep_blockParabolicSet hu hv fun x ↦ ?_
  rw [← append_mem_support_iff hβν hi hj, ← append_mem_support_iff hβν hi' hj']
  exact iff_of_eq (congrArg (· ∈ β.support) (congrFun h x))

/-! ### Concatenation of disjoint contents is an isomorphism onto the corner -/

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} {P : Parameters A k}

/-- **Crossings between concatenations of disjoint contents.** For a word `ω` of a shuffle
`u ≠ 1` and contents `β` and `ν` with disjoint supports, `e(β, ν) ψ_ω e(β, ν) = 0`. -/
theorem concatIdempotent_mul_psi_prod_mul_concatIdempotent
    (hβν : Disjoint β.support ν.support) {ω : List (Fin (n + m - 1))}
    (hω : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m)
      ((permCoxeterSystem (n + m)).wordProd ω))
    (h1 : (permCoxeterSystem (n + m)).wordProd ω ≠ 1) :
    concatIdempotent P n m β ν * (ω.map psi).prod * concatIdempotent P n m β ν = 0 := by
  simp only [concatIdempotent_eq_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
    Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hi' hj'
  rw [e_mul_psi_prod_wordProd P, mul_assoc, e_mul_e, ite_eq_right, mul_zero]
  intro h
  refine h1 (eq_of_append_comp_symm_eq hβν hω (CoxeterSystem.isMinimalCosetRep_one _ _)
    hi hj hi' hj' ?_)
  rw [← h, Function.comp_assoc, Equiv.self_comp_symm, ← Equiv.Perm.inv_def, inv_one,
    Equiv.Perm.coe_one]

/-- **Concatenation of fixed-content algebras is injective**, for all contents `β` and `ν`. -/
theorem contentConcat_injective (P : Parameters A k) (n m : ℕ) (β ν : I →₀ ℕ) :
    Function.Injective (contentConcat P n m β ν) := by
  intro s t hst
  have h := congrArg (fun x ↦ x.val.val) hst
  simp only [val_val_contentConcat] at h
  exact IsIdempotentElem.map_cornerValLinearMap_injective _ _ (concat_injective P n m h)

/-- **For disjoint contents, concatenation is onto the corner of `e(β, ν)`.** If `β` and `ν` have
disjoint supports, then `R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)` is bijective. -/
theorem contentConcat_bijective (hβν : Disjoint β.support ν.support) :
    Function.Bijective (contentConcat P n m β ν) := by
  classical
  refine ⟨contentConcat_injective P n m β ν, fun z ↦ ?_⟩
  have hone := (permCoxeterSystem (n + m)).isMinimalCosetRep_one (blockParabolicSet n m)
  obtain ⟨x, hx⟩ := exists_sum_psi_mul_concat_eq (P := P) (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u) z.val.val
  -- `e(β, ν)` commutes with the image of concatenation, so it can be moved next to `ψ_u`.
  have hcomm (t) : concat P n m t * concatIdempotent P n m β ν =
      concatIdempotent P n m β ν * concat P n m t := by
    rw [concatIdempotent_def, ← map_mul, ← map_mul]
    exact congrArg _ (Subalgebra.mem_center_iff.mp (Algebra.TensorProduct.tmul_mem_center
      (contentIdempotent_mem_center β) (contentIdempotent_mem_center ν)) t)
  have hz : concatIdempotent P n m β ν * z.val.val * concatIdempotent P n m β ν = z.val.val := by
    rw [← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
      ← IsIdempotentElem.Corner.val_mul, IsIdempotentElem.mul_corner_val,
      IsIdempotentElem.corner_val_mul]
  refine ⟨TensorProduct.map (isIdempotentElem_contentIdempotent β).compressLinearMap
    (isIdempotentElem_contentIdempotent ν).compressLinearMap (x ⟨1, hone⟩),
    Subtype.ext (Subtype.ext ?_)⟩
  rw [val_val_contentConcat, IsIdempotentElem.map_cornerValLinearMap_map_compressLinearMap,
    map_mul, map_mul, ← concatIdempotent_def, ← hz, ← hx, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_eq_single ⟨1, hone⟩ (fun u _ hu ↦ ?_) (by simp)]
  · simp only [CoxeterSystem.reducedWord_one, List.map_nil, List.prod_nil, one_mul]
  · rw [mul_assoc, mul_assoc, hcomm, ← mul_assoc, ← mul_assoc,
      concatIdempotent_mul_psi_prod_mul_concatIdempotent hβν, zero_mul]
    · simpa only [CoxeterSystem.wordProd_reducedWord] using u.property
    · simpa only [CoxeterSystem.wordProd_reducedWord, ne_eq, Subtype.ext_iff] using hu

/-- **The corner of a concatenation of disjoint contents.** If the contents `β` and `ν` have
disjoint supports, concatenation is an isomorphism of `k`-algebras from `R(β) ⊗ R(ν)` onto the
corner `e(β, ν) R(β + ν) e(β, ν)`. -/
def contentConcatAlgEquiv (P : Parameters A k) (n m : ℕ) (hβν : Disjoint β.support ν.support) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner ≃ₐ[k]
        (isIdempotentElem_contentConcatIdempotent P n m β ν).Corner :=
  { Equiv.ofBijective _ (contentConcat_bijective (P := P) (n := n) (m := m) hβν) with
    map_mul' := map_mul (contentConcat P n m β ν)
    map_add' := map_add (contentConcat P n m β ν)
    map_smul' := contentConcat_smul }

@[simp]
theorem contentConcatAlgEquiv_apply (hβν : Disjoint β.support ν.support)
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    contentConcatAlgEquiv P n m hβν t = contentConcat P n m β ν t := (rfl)

end TauCeti.KLR.QuiverHeckeAlgebra
