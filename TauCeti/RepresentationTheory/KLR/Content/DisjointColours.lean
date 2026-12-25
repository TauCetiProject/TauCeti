/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Induction
import TauCeti.RepresentationTheory.KLR.Content.Induction.Exact
import TauCeti.RepresentationTheory.KLR.Grading

/-!
# Concatenation of quiver Hecke algebras of disjoint contents

Assume the colour set `I` is finite and the contents `β` and `ν` share no colour. In a sequence
of content `β + ν`, the strands belonging to `β` are those coloured by its support. If the sequence
is a concatenation `ij` with `i` of content `β` and `j` of content `ν`, these are the first
`n` strands. Hence a crossing word of a nontrivial `(n, m)`-shuffle never leads from one
concatenation to another. The only shuffle surviving in `e(β, ν) R(β + ν) e(β, ν)` is the identity.
This gives the algebra isomorphism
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
* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcat_bijective`: concatenation
  `R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)` is bijective for contents with disjoint supports.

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

/-! ### Idempotents and crossings for disjoint contents -/

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} {P : Parameters A k}

open scoped Classical in
/-- **The shuffled idempotents decompose `e(β + ν)`.** For contents `β` and `ν` of heights `n` and
`m` with disjoint supports, `e(β + ν)` is the sum of the idempotents `e((ij) ∘ u⁻¹)` over the
`(n, m)`-shuffles `u` and the sequences `i` of content `β` and `j` of content `ν`. -/
theorem sum_e_append_comp_symm_eq_contentIdempotent (hβν : Disjoint β.support ν.support)
    (hβ : β.degree = n) (hν : ν.degree = m) :
    ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      ∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
        e (P := P) (Fin.append i j ∘ u.val.symm) = contentIdempotent (β + ν) := by
  rw [contentIdempotent_def]
  simp only [← Finset.sum_product']
  refine Finset.sum_nbij (fun p ↦ Fin.append p.2.1 p.2.2 ∘ p.1.val.symm) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨u, i, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [content_comp_perm, content_append, hp.1, hp.2]
  · rintro ⟨u, i, j⟩ hp ⟨u', i', j'⟩ hp' h
    simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, Finset.mem_univ, true_and] at hp hp'
    obtain rfl : u = u' := Subtype.ext
      (eq_of_append_comp_symm_eq hβν u.property u'.property hp.1 hp.2 hp'.1 hp'.2 h)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ((Fin.appendEquiv n m).injective
      (a₁ := (i, j)) (a₂ := (i', j')) (u.val.symm.surjective.injective_comp_right h))
    rfl
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨i, j, u, hi, hj, hu, h⟩ := exists_append_comp_symm_eq hβ hν hq
    exact ⟨(⟨u, hu⟩, i, j), by simp [hi, hj], h⟩

/-- Let `ω` be a word of an `(n, m)`-shuffle `v`. For disjoint contents and a shuffle `u`,
`e((ij) ∘ u⁻¹) ψ_ω e(β, ν)` is `ψ_ω e(ij)` if `u = v` and zero otherwise. -/
theorem e_append_comp_symm_mul_psi_prod_mul_concatIdempotent
    (hβν : Disjoint β.support ν.support) {ω : List (Fin (n + m - 1))}
    {u v : Equiv.Perm (Fin (n + m))} (hωv : (permCoxeterSystem (n + m)).wordProd ω = v)
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u)
    (hv : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) v)
    {i : Fin n → I} {j : Fin m → I} (hi : content i = β) (hj : content j = ν) :
    e (P := P) (Fin.append i j ∘ u.symm) * ((ω.map psi).prod * concatIdempotent P n m β ν) =
      if u = v then (ω.map psi).prod * e (Fin.append i j) else 0 := by
  rw [← mul_assoc, e_mul_psi_prod_wordProd, hωv, mul_assoc]
  split_ifs with huv
  · rw [huv, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      e_append_mul_concatIdempotent, ite_eq_left ⟨hi, hj⟩]
  rw [concatIdempotent_eq_sum, Finset.mul_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' hi' ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j' hj' ↦ ?_
  rw [e_mul_e, ite_eq_right]
  intro heq
  refine huv (eq_of_append_comp_symm_eq hβν hu hv hi hj (Finset.mem_filter.mp hi').2
    (Finset.mem_filter.mp hj').2 ?_)
  rw [← heq, Function.comp_assoc _ _ v.symm, Equiv.self_comp_symm, Function.comp_id]

/-- **Crossings between concatenations of disjoint contents.** For a word `ω` of a shuffle
`u ≠ 1` and contents `β` and `ν` with disjoint supports, `e(β, ν) ψ_ω e(β, ν) = 0`. -/
theorem concatIdempotent_mul_psi_prod_mul_concatIdempotent_eq_zero
    (hβν : Disjoint β.support ν.support) {ω : List (Fin (n + m - 1))}
    (hω : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m)
      ((permCoxeterSystem (n + m)).wordProd ω))
    (h1 : (permCoxeterSystem (n + m)).wordProd ω ≠ 1) :
    concatIdempotent P n m β ν * (ω.map psi).prod * concatIdempotent P n m β ν = 0 := by
  rw [mul_assoc]
  conv_lhs =>
    arg 1
    rw [concatIdempotent_eq_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have h := e_append_comp_symm_mul_psi_prod_mul_concatIdempotent (P := P) hβν rfl
    (CoxeterSystem.isMinimalCosetRep_one _ _) hω
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [ite_eq_right (Ne.symm h1)] at h
  simpa only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using h

/-! ### Concatenation of disjoint contents is an isomorphism onto the corner -/

/-- **For disjoint contents, concatenation is onto the corner of `e(β, ν)`.** If `β` and `ν` have
disjoint supports, then `R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)` is bijective. -/
theorem contentConcat_bijective (hβν : Disjoint β.support ν.support) :
    Function.Bijective (contentConcat P n m β ν) := by
  classical
  refine ⟨contentConcat_injective P n m β ν, fun z ↦ ?_⟩
  let W := permCoxeterSystem (n + m)
  let oneShuffle : {u // W.IsMinimalCosetRep (blockParabolicSet n m) u} :=
    ⟨1, W.isMinimalCosetRep_one _⟩
  let b := inductionBimoduleShuffleBasis P β ν W.reducedWord
    (fun u _ ↦ W.isReduced_reducedWord u) (fun u _ ↦ W.wordProd_reducedWord u)
  let g := b.repr (IsIdempotentElem.InductionBimodule.mk z.val)
  have hz : ∑ u, (g u • b u).val.val = z.val.val := by
    -- Transport the basis expansion along the linear equivalence with the left ideal.
    have h := congrArg (fun x ↦ (IsIdempotentElem.InductionBimodule.toIdeal x).val.val)
      (b.sum_repr (IsIdempotentElem.InductionBimodule.mk z.val))
    rw [map_sum, Submodule.coe_sum, IsIdempotentElem.Corner.val_sum] at h
    simpa only [IsIdempotentElem.InductionBimodule.coe_toIdeal,
      IsIdempotentElem.InductionBimodule.val_mk, IsIdempotentElem.corner_val_mul] using h
  have hsmul (u) : (g u • b u).val = (b u).val * (contentConcat P n m β ν (g u).unop).val := by
    simpa only [MulOpposite.op_unop] using
      IsIdempotentElem.InductionBimodule.val_op_smul (g u).unop (b u)
  simp only [hsmul] at hz
  simp only [IsIdempotentElem.Corner.val_mul, b, val_val_inductionBimoduleShuffleBasis] at hz
  refine ⟨(g oneShuffle).unop, Subtype.ext (Subtype.ext ?_)⟩
  calc
    _ = concatIdempotent P n m β ν *
        (∑ u : {u // W.IsMinimalCosetRep (blockParabolicSet n m) u},
          ((W.reducedWord u.val).map psi).prod * concatIdempotent P n m β ν *
          (contentConcat P n m β ν (g u).unop).val.val) := by
      rw [Finset.mul_sum, Finset.sum_eq_single oneShuffle (fun u _ hu ↦ ?_) (by simp)]
      · simp [oneShuffle, W, ← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
          IsIdempotentElem.mul_corner_val]
      · have hword : (permCoxeterSystem (n + m)).wordProd (W.reducedWord u.val) = u.val := by
          simpa only [W] using W.wordProd_reducedWord u.val
        have hzero := concatIdempotent_mul_psi_prod_mul_concatIdempotent_eq_zero
          (P := P) hβν (by rw [hword]; exact u.property)
          (by rw [hword]; exact fun heq ↦ hu (Subtype.ext heq))
        calc
          _ = (concatIdempotent P n m β ν * ((W.reducedWord u.val).map psi).prod *
              concatIdempotent P n m β ν) * (contentConcat P n m β ν (g u).unop).val.val := by
            simp only [mul_assoc]
          _ = 0 := by rw [hzero, zero_mul]
    _ = z.val.val := by
      rw [hz, ← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
        IsIdempotentElem.mul_corner_val]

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

/-- The inverse of the disjoint-content equivalence recovers a tensor from its concatenation. -/
@[simp]
theorem contentConcatAlgEquiv_symm_contentConcat (hβν : Disjoint β.support ν.support)
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    (contentConcatAlgEquiv P n m hβν).symm (contentConcat P n m β ν t) = t := by
  rw [← contentConcatAlgEquiv_apply hβν, AlgEquiv.symm_apply_apply]

/-- Concatenating the inverse image under the disjoint-content equivalence recovers the corner
element. -/
@[simp]
theorem contentConcat_contentConcatAlgEquiv_symm (hβν : Disjoint β.support ν.support)
    (z : (isIdempotentElem_contentConcatIdempotent P n m β ν).Corner) :
    contentConcat P n m β ν ((contentConcatAlgEquiv P n m hβν).symm z) = z := by
  rw [← contentConcatAlgEquiv_apply hβν, AlgEquiv.apply_symm_apply]

end TauCeti.KLR.QuiverHeckeAlgebra
