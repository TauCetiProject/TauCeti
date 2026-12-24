/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.DisjointColours
import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.RingTheory.Idempotents.Corner.MatrixUnits
import TauCeti.RingTheory.Idempotents.Corner.TensorProduct

/-!
# Quiver Hecke algebras of disconnected contents are matrix algebras

Let `β` and `ν` be contents of heights `n` and `m` such that no colour of `β` is joined to a colour
of `ν` in the Dynkin diagram: `A.cartan c d = 0` for `c` in the support of `β` and `d` in the
support of `ν`. This file proves that

`R(β + ν) ≃ Mat(R(β) ⊗ R(ν))`,

square matrices indexed by the `(n, m)`-shuffles, so of size `(n + m).choose n`. No assumption is
made on the coefficient ring or on the parameters. For two single strands it is the isomorphism of
`R(α_c + α_d)` with `2 × 2` matrices over a polynomial ring in two variables, which
`TauCeti.KLR.QuiverHeckeAlgebra.cornerMatrixEquiv` gives in explicit generators.

The proof has three steps.

* Disconnected colours are distinct, so concatenation identifies `R(β) ⊗ R(ν)` with the corner
  `e(β, ν) R(β + ν) e(β, ν)`
  (`TauCeti.KLR.QuiverHeckeAlgebra.contentConcatAlgEquiv`).
* The square of a crossing of two disconnected colours is a unit of the coefficient ring. Hence a
  reduced crossing word all of whose inversions are pairs of disconnected colours is invertible
  between the idempotents of its two colour sequences, the inverse being a multiple of the reversed
  word. An `(n, m)`-shuffle only inverts letters of different blocks, so this applies to the
  shuffle crossings `ψ_u e(β, ν)`.
* A sequence of content `β + ν` is `(ij) ∘ u⁻¹` for exactly one shuffle `u` and sequences `i` of
  content `β` and `j` of content `ν`. Therefore `e(β + ν)` is the sum over the shuffles `u` of
  orthogonal idempotents, each equivalent to `e(β, ν)` through `ψ_u e(β, ν)`.

An algebra whose unit decomposes in this way through an idempotent is a matrix algebra over the
corner of that idempotent (`IsIdempotentElem.algEquivMatrixCorner`).

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv`: the isomorphism of `R(β + ν)` with
  matrices over `R(β) ⊗ R(ν)`, for a choice of reduced words of the shuffles.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.exists_unit_psi_prod_mul_psi_prod_reverse`: reduced crossing
  words of disconnected colours are invertible.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_apply_eq_iff`: the matrix of `x` is
  characterised by the coordinates of left multiplication by `x` on the shuffle crossings.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_contentConcat` and
  `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_compress_e`: the matrices of concatenated
  elements and of sequence idempotents.
* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_matrix_choose`: the isomorphism with matrices
  of size `(n + m).choose n`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.4.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1 and Proposition 2.16.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [DecidableEq I] {n m : ℕ} {β ν : I →₀ ℕ}

/-! ### Shuffles of concatenated sequences -/

/-- **A sequence of content `β + ν` is a shuffled concatenation.** If `β` and `ν` have heights `n`
and `m`, every sequence of content `β + ν` is `(ij) ∘ u⁻¹` for a sequence `i` of content `β`, a
sequence `j` of content `ν` and an `(n, m)`-shuffle `u`. -/
theorem exists_append_comp_symm_eq (hβ : β.degree = n) (hν : ν.degree = m) {q : Fin (n + m) → I}
    (hq : content q = β + ν) :
    ∃ i : Fin n → I, ∃ j : Fin m → I, ∃ u : Equiv.Perm (Fin (n + m)),
      content i = β ∧ content j = ν ∧
        (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
          Fin.append i j ∘ u.symm = q := by
  obtain ⟨i, rfl⟩ := exists_content_iff.mpr hβ
  obtain ⟨j, rfl⟩ := exists_content_iff.mpr hν
  obtain ⟨w, rfl⟩ := content_eq_content_iff.mp (hq.trans (content_append i j).symm)
  -- Factor `w⁻¹ = u (σ ⊕ τ)`; the block permutation is absorbed into `i` and `j`.
  obtain ⟨⟨u, σ, τ⟩, huw⟩ := (minimalCosetRepProdFinSumPermEquiv n m).surjective w⁻¹
  rw [minimalCosetRepProdFinSumPermEquiv_apply] at huw
  refine ⟨i ∘ ⇑σ⁻¹, j ∘ ⇑τ⁻¹, u, content_comp_perm i _, content_comp_perm j _, u.property, ?_⟩
  have hw : w = Equiv.Perm.finSumPerm σ⁻¹ τ⁻¹ * u.val⁻¹ := by
    rw [← inv_inv w, ← huw, mul_inv_rev, Equiv.Perm.finSumPerm_inv]
  have happ : Fin.append (i ∘ ⇑σ⁻¹) (j ∘ ⇑τ⁻¹) =
      Fin.append i j ∘ Equiv.Perm.finSumPerm σ⁻¹ τ⁻¹ := by
    ext x
    induction x using Fin.addCases <;> simp
  rw [happ, hw, Function.comp_assoc, ← Equiv.Perm.inv_def, ← Equiv.Perm.coe_mul]

/-- An inversion of an `(n, m)`-shuffle consists of a letter of the first block and a letter of the
second block. -/
private theorem exists_castAdd_natAdd_of_isMinimalCosetRep {u : Equiv.Perm (Fin (n + m))}
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u)
    {a b : Fin (n + m)} (hab : a < b) (h : u b < u a) :
    ∃ a' b', a = Fin.castAdd m a' ∧ b = Fin.natAdd n b' := by
  obtain ⟨h₁, h₂⟩ := isMinimalCosetRep_blockParabolicSet_iff.mp hu
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact absurd (h₁ ((Fin.strictMono_castAdd m).lt_iff_lt.mp hab)) h.not_gt
    | right b => exact ⟨a, b, rfl, rfl⟩
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      have := Fin.lt_def.mp hab
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    | right b => exact absurd (h₂ ((Fin.strictMono_natAdd n).lt_iff_lt.mp hab)) h.not_gt

omit [DecidableEq I] in
/-- Contents with pairwise disconnected colours have disjoint supports. -/
theorem disjoint_support_of_cartan_eq_zero {A : SymmetrizableDatum I}
    (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0) : Disjoint β.support ν.support :=
  Finset.disjoint_left.mpr fun c hc hc' ↦ A.ne_of_cartan_eq_zero (h c hc c hc') rfl

/-! ### Crossing words of disconnected colours are invertible -/

section Crossings

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)

/-- For disconnected neighbouring colours, `ψᵣ²` acts by one and the same unit of `k` on the
sequence `l` and on the sequence obtained by swapping these colours. -/
private theorem exists_unit_psi_mul_self_mul_e {r : Fin (n - 1)} {l : Fin n → I}
    (hA : A.cartan (l ⟨r, by omega⟩) (l ⟨r + 1, by omega⟩) = 0) :
    ∃ t : kˣ, psi r * psi r * e (P := P) l = (t : k) • e l ∧
      psi r * psi r * e (P := P) (l ∘ transposition r) = (t : k) • e (l ∘ transposition r) := by
  have h₁ : (l ∘ transposition r) ⟨r, by omega⟩ = l ⟨r + 1, by omega⟩ := by
    simp [mk_eq_strand, mk_eq_strandSucc]
  have h₂ : (l ∘ transposition r) ⟨r + 1, by omega⟩ = l ⟨r, by omega⟩ := by
    simp [mk_eq_strand, mk_eq_strandSucc]
  have hA' : A.cartan ((l ∘ transposition r) ⟨r, by omega⟩)
      ((l ∘ transposition r) ⟨r + 1, by omega⟩) = 0 := by
    rw [h₁, h₂]
    exact (A.isGeneralizedCartan.zero_comm _ _).mp hA
  have ht := psi_mul_self_mul_e_of_cartan_eq_zero (P := P) r l (A.ne_of_cartan_eq_zero hA) hA
  have ht' := psi_mul_self_mul_e_of_cartan_eq_zero (P := P) r (l ∘ transposition r)
    (A.ne_of_cartan_eq_zero hA') hA'
  rw [← Algebra.smul_def] at ht ht'
  refine ⟨P.t _ _ (A.ne_of_cartan_eq_zero hA), ht, ?_⟩
  rw [P.t_symm _ _ _ hA]
  simpa only [h₁, h₂] using ht'

/-- **Crossing words of disconnected colours are invertible.** Let `ω` be a reduced word of `w` and
`l` a sequence such that `w` only crosses strands of disconnected colours: `A.cartan (l a) (l b)`
vanishes for every inversion `a < b`, `w b < w a`. Then `ψ_(ωʳᵉᵛ) ψ_ω e(l) = c e(l)` and
`ψ_ω ψ_(ωʳᵉᵛ) e(l ∘ w⁻¹) = c e(l ∘ w⁻¹)` for a unit `c` of `k`, so that `ψ_ω e(l)` and
`c⁻¹ e(l) ψ_(ωʳᵉᵛ)` are mutually inverse. -/
theorem exists_unit_psi_prod_mul_psi_prod_reverse {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) {l : Fin n → I}
    (hl : ∀ a b, a < b → (permCoxeterSystem n).wordProd ω b < (permCoxeterSystem n).wordProd ω a →
      A.cartan (l a) (l b) = 0) :
    ∃ c : kˣ, (ω.map psi).reverse.prod * (ω.map psi).prod * e (P := P) l = (c : k) • e l ∧
      (ω.map psi).prod * (ω.map psi).reverse.prod *
        e (P := P) (l ∘ ((permCoxeterSystem n).wordProd ω).symm) =
          (c : k) • e (l ∘ ((permCoxeterSystem n).wordProd ω).symm) := by
  induction ω with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons r ω ih =>
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    have hdesc := isLeftDescent_permCoxeterSystem_iff.mp
      hω.isLeftDescent_wordProd_cons
    simp only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple] at hl hdesc ⊢
    set w := (permCoxeterSystem n).wordProd ω with hw
    have hab : w.symm (strand r) < w.symm (strandSucc r) := by
      simpa [Equiv.Perm.inv_def] using hdesc
    -- The inversions of `w` stay inversions of `s_r w`, which has one more, at the letter `r`.
    obtain ⟨c, hc, hc'⟩ := ih hω' fun a b hlt hinv ↦ hl a b hlt <| by
      refine lt_of_not_ge fun hge ↦ ?_
      have hne := (transposition r).injective.ne (w.injective.ne hlt.ne)
      obtain ⟨h₁, h₂⟩ := eq_strand_of_transposition_lt hinv
        (lt_of_le_of_ne (by simpa using hge) (by simpa using hne))
      rw [← h₁, ← h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hab
      exact hab.not_gt hlt
    have hA : A.cartan (l (w.symm (strand r))) (l (w.symm (strandSucc r))) = 0 :=
      hl _ _ hab (by simp [Fin.lt_def])
    -- On either side of the crossing at `r`, the square of `ψ_r` is the same unit.
    obtain ⟨t, ht, ht'⟩ := exists_unit_psi_mul_self_mul_e P (l := l ∘ w.symm)
      (by simpa only [mk_eq_strand, mk_eq_strandSucc, Function.comp_apply] using hA)
    have hsymm : l ∘ (transposition r * w).symm = (l ∘ w.symm) ∘ transposition r := by
      rw [Function.comp_assoc, Equiv.Perm.mul_def, Equiv.symm_trans, symm_transposition,
        Equiv.coe_trans]
    have hcomm : e (P := P) (l ∘ w.symm) * (ω.map psi).prod = (ω.map psi).prod * e l := by
      rw [e_mul_psi_prod_wordProd, Function.comp_assoc, ← hw, Equiv.symm_comp_self,
        Function.comp_id]
    have hcomm' : e (P := P) (l ∘ w.symm) * psi r =
        psi r * e ((l ∘ w.symm) ∘ transposition r) := by
      rw [e_mul_psi, transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc]
    refine ⟨t * c, ?_, ?_⟩
    · calc _ = (ω.map psi).reverse.prod *
            (psi r * psi r * (e (l ∘ w.symm) * (ω.map psi).prod)) := by
            simp only [hcomm, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
              List.prod_nil, mul_one, mul_assoc]
        _ = _ := by
            rw [← mul_assoc (psi r * psi r), ht, smul_mul_assoc, hcomm, mul_smul_comm, ← mul_assoc,
              hc, smul_smul, Units.val_mul]
    · rw [hsymm]
      calc _ = psi r * ((ω.map psi).prod * (ω.map psi).reverse.prod * e (l ∘ w.symm)) * psi r := by
            simp only [hcomm', List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
              List.prod_nil, mul_one, mul_assoc]
        _ = _ := by
            rw [hc', mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm', ← mul_assoc, ht', smul_smul,
              mul_comm, Units.val_mul]

end Crossings

/-! ### Rows of shuffle crossings -/

section Rows

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)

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

/-- **Shuffle crossings of disconnected contents have an inverse.** For a reduced word `ω` of an
`(n, m)`-shuffle `u`, the crossing `ψ_ω e(β, ν)` has a left inverse `r ∈ e(β, ν) Rₙ₊ₘ`, and
`ψ_ω e(β, ν) r` is the sum of the idempotents `e((ij) ∘ u⁻¹)`. -/
private theorem exists_row (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
    {ω : List (Fin (n + m - 1))} (hω : (permCoxeterSystem (n + m)).IsReduced ω)
    {u : Equiv.Perm (Fin (n + m))} (hωu : (permCoxeterSystem (n + m)).wordProd ω = u)
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u) :
    ∃ r : QuiverHeckeAlgebra P (n + m), concatIdempotent P n m β ν * r = r ∧
      r * ((ω.map psi).prod * concatIdempotent P n m β ν) = concatIdempotent P n m β ν ∧
      (ω.map psi).prod * concatIdempotent P n m β ν * r =
        ∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
          e (Fin.append i j ∘ u.symm) := by
  have hunit (i : Fin n → I) (j : Fin m → I) : ∃ c : kˣ, content i = β → content j = ν →
      (ω.map psi).reverse.prod * (ω.map psi).prod * e (P := P) (Fin.append i j) =
          (c : k) • e (Fin.append i j) ∧
        (ω.map psi).prod * (ω.map psi).reverse.prod * e (P := P) (Fin.append i j ∘ u.symm) =
          (c : k) • e (Fin.append i j ∘ u.symm) := by
    by_cases hij : content i = β ∧ content j = ν
    · obtain ⟨c, hc⟩ := exists_unit_psi_prod_mul_psi_prod_reverse P hω (l := Fin.append i j)
        fun a b hab hinv ↦ by
          rw [hωu] at hinv
          obtain ⟨a, b, rfl, rfl⟩ := exists_castAdd_natAdd_of_isMinimalCosetRep hu hab hinv
          rw [Fin.append_left, Fin.append_right]
          exact h _ (by simp [← hij.1, support_content]) _ (by simp [← hij.2, support_content])
      exact ⟨c, fun _ _ ↦ hωu ▸ hc⟩
    · exact ⟨1, fun hi hj ↦ absurd ⟨hi, hj⟩ hij⟩
  choose c hc using hunit
  -- The crossing words carry the sequence `l` to `l ∘ u⁻¹` and back.
  have hrev (l : Fin (n + m) → I) : e (P := P) l * (ω.map psi).reverse.prod =
      (ω.map psi).reverse.prod * e (l ∘ u.symm) := by
    rw [psi_prod_reverse_mul_e, hωu, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have hfwd (l : Fin (n + m) → I) : e (P := P) (l ∘ u.symm) * (ω.map psi).prod =
      (ω.map psi).prod * e l := by
    rw [e_mul_psi_prod_wordProd, hωu, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
    ((c i j)⁻¹ : kˣ).val • (e (Fin.append i j) * (ω.map psi).reverse.prod), ?_, ?_, ?_⟩
  · simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [concatIdempotent_mul_e_append, ite_eq_left
      ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩]
  · conv_rhs => rw [concatIdempotent_eq_sum]
    simp only [Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    replace hi := (Finset.mem_filter.mp hi).2
    replace hj := (Finset.mem_filter.mp hj).2
    rw [hrev, mul_assoc, ← mul_assoc (e _), hfwd, mul_assoc, e_append_mul_concatIdempotent,
      ite_eq_left ⟨hi, hj⟩, ← mul_assoc, (hc i j hi hj).1, smul_smul, Units.inv_mul, one_smul]
  · simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    replace hi := (Finset.mem_filter.mp hi).2
    replace hj := (Finset.mem_filter.mp hj).2
    rw [mul_assoc, ← mul_assoc (concatIdempotent P n m β ν), concatIdempotent_mul_e_append,
      ite_eq_left ⟨hi, hj⟩, hrev, ← mul_assoc, (hc i j hi hj).2, smul_smul, Units.inv_mul, one_smul]

/-- For disjoint contents, `e((ij) ∘ u⁻¹) ψ_ω e(β, ν)` vanishes unless `ω` is a word of the shuffle
`u`, in which case it is `ψ_ω e(ij)`. -/
private theorem e_append_comp_symm_mul_psi_prod_mul_concatIdempotent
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

open scoped Classical in
/-- The shuffle crossings `ψ_(ω u) e(β, ν)` of disconnected contents are the columns of a
decomposition of `e(β + ν)` through `e(β, ν)`: there are rows `r_u` with
`r_u ψ_(ω v) e(β, ν) = δ_{uv} e(β, ν)` and `∑_u ψ_(ω u) e(β, ν) r_u = e(β + ν)`. -/
private theorem exists_rows (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
    (hβ : β.degree = n) (hν : ν.degree = m)
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ∃ r : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P (n + m),
      (∀ u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        r u * (((ω v).map psi).prod * concatIdempotent P n m β ν) =
        if u = v then concatIdempotent P n m β ν else 0) ∧
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concatIdempotent P n m β ν * r u =
        contentIdempotent (β + ν) := by
  have hdisj := disjoint_support_of_cartan_eq_zero h
  choose r hr hleft hright using
    fun u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} ↦
      exists_row P h (hω u u.property) (hprod u u.property) u.property
  refine ⟨r, fun u v ↦ ?_, ?_⟩
  · split_ifs with huv
    · rw [← huv, hleft]
    -- The row at `u` and the column at `v` pass through distinct shuffled sequences.
    have hrow : r u = r u * (((ω u).map psi).prod * concatIdempotent P n m β ν * r u) := by
      rw [← mul_assoc, hleft, hr]
    rw [hrow, hright, mul_assoc, Finset.sum_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [e_append_comp_symm_mul_psi_prod_mul_concatIdempotent P hdisj (hprod v v.property)
      u.property v.property (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2,
      ite_eq_right (Subtype.coe_ne_coe.mpr huv)]
  · simp only [hright]
    exact sum_e_append_comp_symm_eq_contentIdempotent P hdisj hβ hν

end Rows

/-! ### The matrix algebra -/

section Matrix

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)
  (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
  (hβ : β.degree = n) (hν : ν.degree = m)
  (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
  (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).IsReduced (ω u))
  (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).wordProd (ω u) = u)

/-- The shuffle crossing `ψ_(ω u) e(β, ν)`, as an element of `R(β + ν)`. -/
private def column (β ν : I →₀ ℕ) (u : Equiv.Perm (Fin (n + m))) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner :=
  (isIdempotentElem_contentIdempotent (β + ν)).compress
    (((ω u).map psi).prod * concatIdempotent P n m β ν)

private theorem val_column (u : Equiv.Perm (Fin (n + m))) :
    (column P ω β ν u).val = ((ω u).map psi).prod * concatIdempotent P n m β ν := by
  rw [column, IsIdempotentElem.val_compress, mul_assoc, mul_assoc,
    concatIdempotent_mul_contentIdempotent_add, ← mul_assoc,
    (isMulCentral_contentIdempotent (β + ν)).comm, mul_assoc,
    contentIdempotent_add_mul_concatIdempotent]

open scoped Classical in
include h hβ hν hω hprod in
/-- The decomposition of `exists_rows`, inside `R(β + ν)`. -/
private theorem exists_corner_rows :
    ∃ r : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner,
      (∀ u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        r u * column P ω β ν v = if u = v then contentConcatIdempotent P n m β ν else 0) ∧
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        column P ω β ν u * r u = 1 := by
  obtain ⟨r, hr, hsum⟩ := exists_rows P h hβ hν ω hω hprod
  let φ := (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).compressAlgHom k
    (isMulCentral_contentIdempotent (β + ν))
  have hf : φ (concatIdempotent P n m β ν) = contentConcatIdempotent P n m β ν :=
    Subtype.ext (by simp [φ])
  have hcol (u) : column P ω β ν u = φ (((ω u).map psi).prod * concatIdempotent P n m β ν) := by
    rw [column, IsIdempotentElem.compressAlgHom_apply]
  refine ⟨fun u ↦ φ (r u), fun u v ↦ ?_, ?_⟩
  · rw [hcol, ← map_mul, hr, apply_ite φ, map_zero, hf]
  · simp only [hcol, ← map_mul]
    rw [← map_sum, hsum, IsIdempotentElem.compressAlgHom_self]

open scoped Classical in
/-- **Quiver Hecke algebras of disconnected contents are matrix algebras.** Let `β` and `ν` be
contents of heights `n` and `m` such that `A.cartan c d = 0` for every colour `c` of `β` and every
colour `d` of `ν`. Then `R(β + ν)` is the algebra of square matrices over `R(β) ⊗ R(ν)` indexed by
the `(n, m)`-shuffles, of which there are `(n + m).choose n`
(`TauCeti.card_isMinimalCosetRep_blockParabolicSet`).

The isomorphism is left multiplication in coordinates: for a choice of reduced words `ω u` of the
shuffles, column `v` of the matrix of `x` consists of the coordinates of `x ψ_(ω v) e(β, ν)` on the
shuffle crossings `ψ_(ω u) e(β, ν)`
(`TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_apply_eq_iff`). -/
def contentMatrixAlgEquiv :
    (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner ≃ₐ[k]
      Matrix {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
        {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
        ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :=
  haveI H := exists_corner_rows P h hβ hν ω hω hprod
  ((isIdempotentElem_contentConcatIdempotent P n m β ν).algEquivMatrixCorner k
    H.choose_spec.1 H.choose_spec.2).trans
  (contentConcatAlgEquiv P n m (disjoint_support_of_cartan_eq_zero h)).symm.mapMatrix

open scoped Classical in
/-- The entries of the matrix of `x ∈ R(β + ν)` are the coordinates of left multiplication by `x`
on the shuffle crossings: `x ψ_(ω v) e(β, ν) = ∑_u ψ_(ω u) ι(x_{uv})`, where `ι` is
concatenation. -/
theorem sum_psi_mul_contentConcat_contentMatrixAlgEquiv
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)
    (v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      ((ω u).map psi).prod *
        (contentConcat P n m β ν (contentMatrixAlgEquiv P h hβ hν ω hω hprod x u v)).val.val =
      x.val * ((ω v).map psi).prod * concatIdempotent P n m β ν := by
  obtain ⟨hr, hsum⟩ := (exists_corner_rows P h hβ hν ω hω hprod).choose_spec
  have hx := congrArg Subtype.val (IsIdempotentElem.sum_mul_algEquivMatrixCorner_apply (A := k)
    (isIdempotentElem_contentConcatIdempotent P n m β ν) hr hsum x v)
  rw [IsIdempotentElem.Corner.val_sum, IsIdempotentElem.Corner.val_mul, val_column,
    ← mul_assoc] at hx
  rw [← hx]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [contentMatrixAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
    ← contentConcatAlgEquiv_apply (disjoint_support_of_cartan_eq_zero h),
    AlgEquiv.apply_symm_apply, IsIdempotentElem.Corner.val_mul, val_column, mul_assoc,
    ← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
    IsIdempotentElem.mul_corner_val]

open scoped Classical in
/-- **Coordinates characterise the matrix.** A matrix `M` over `R(β) ⊗ R(ν)` is the matrix of
`x ∈ R(β + ν)` exactly when its columns are the coordinates of the elements `x ψ_(ω v) e(β, ν)` on
the shuffle crossings. In particular `contentMatrixAlgEquiv` depends only on the shuffle
crossings `ψ_(ω u) e(β, ν)`. -/
theorem contentMatrixAlgEquiv_apply_eq_iff
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)
    (M : Matrix {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod x = M ↔
      ∀ v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        x.val * ((ω v).map psi).prod * concatIdempotent P n m β ν =
          ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
            ((ω u).map psi).prod * (contentConcat P n m β ν (M u v)).val.val := by
  simp only [← sum_psi_mul_contentConcat_contentMatrixAlgEquiv P h hβ hν ω hω hprod x]
  refine ⟨fun hM v ↦ by rw [hM], fun hM ↦ Matrix.ext fun u v ↦ ?_⟩
  -- The shuffle crossings are independent over the image of concatenation.
  have hv := hM v
  simp only [val_val_contentConcat, ← shuffleConcatMap_apply (P := P) ω] at hv
  exact IsIdempotentElem.map_cornerValLinearMap_injective _ _
    (congrFun ((shuffleConcatMap_bijective ω hω hprod).injective hv) u)

open scoped Classical in
/-- The shuffle expansion of column `v` of a diagonal matrix unit with entry `t`. -/
private theorem sum_psi_mul_contentConcat_single
    (u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    ∑ w : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω w).map psi).prod * (contentConcat P n m β ν (Matrix.single u u t w v)).val.val =
      if u = v then ((ω u).map psi).prod * (contentConcat P n m β ν t).val.val else 0 := by
  rw [Finset.sum_eq_single u (fun w _ hw ↦ ?_) (by simp)]
  · split_ifs with huv
    · rw [huv, Matrix.single_apply_same]
    · rw [Matrix.single_apply_of_col_ne _ _ huv, map_zero]
      simp
  · rw [Matrix.single_apply_of_row_ne hw.symm, map_zero]
    simp

open scoped Classical in
/-- The isomorphism with matrices sends the idempotent `e((ij) ∘ u⁻¹)`, for a shuffle `u` and
sequences `i` of content `β` and `j` of content `ν`, to the diagonal matrix unit at `u` with entry
`e(i) ⊗ e(j)`. -/
@[simp]
theorem contentMatrixAlgEquiv_compress_e
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    {i : Fin n → I} {j : Fin m → I} (hi : content i = β) (hj : content j = ν) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod
        ((isIdempotentElem_contentIdempotent (β + ν)).compress
          (e (Fin.append i j ∘ u.val.symm))) =
      Matrix.single u u ((isIdempotentElem_contentIdempotent β).compress (e i) ⊗ₜ[k]
        (isIdempotentElem_contentIdempotent ν).compress (e j)) := by
  have hdisj := disjoint_support_of_cartan_eq_zero h
  refine (contentMatrixAlgEquiv_apply_eq_iff P h hβ hν ω hω hprod _ _).mpr fun v ↦ ?_
  have hval {q : Fin (n + m) → I} (hq : content q = β + ν) :
      ((isIdempotentElem_contentIdempotent (P := P) (β + ν)).compress (e q)).val = e q := by
    simp [hq]
  have hij : content (Fin.append i j) = β + ν := by rw [content_append, hi, hj]
  rw [sum_psi_mul_contentConcat_single, hval (by rw [content_comp_perm, hij]), mul_assoc,
    e_append_comp_symm_mul_psi_prod_mul_concatIdempotent P hdisj (hprod v v.property)
      u.property v.property hi hj, val_contentConcat_compress_e_tmul_compress_e hi hj, hval hij]
  split_ifs with h₁ h₂ h₂
  · rw [Subtype.ext h₁]
  · exact absurd (Subtype.ext h₁) h₂
  · exact absurd (congrArg Subtype.val h₂) h₁
  · rfl

open scoped Classical in
/-- The isomorphism with matrices sends the concatenation `ι(t)` of `t ∈ R(β) ⊗ R(ν)` to the
matrix with entry `t` at the identity shuffle and zero elsewhere. -/
@[simp]
theorem contentMatrixAlgEquiv_contentConcat
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod (contentConcat P n m β ν t).val =
      Matrix.single ⟨1, (permCoxeterSystem (n + m)).isMinimalCosetRep_one _⟩
        ⟨1, (permCoxeterSystem (n + m)).isMinimalCosetRep_one _⟩ t := by
  have hdisj := disjoint_support_of_cartan_eq_zero h
  refine (contentMatrixAlgEquiv_apply_eq_iff P h hβ hν ω hω hprod _ _).mpr fun v ↦ ?_
  have hone := (permCoxeterSystem (n + m)).isMinimalCosetRep_one (blockParabolicSet n m)
  have hω₁ : ω 1 = [] := by
    rw [← List.length_eq_zero_iff, ← (hω 1 hone).eq, hprod 1 hone, CoxeterSystem.length_one]
  have habs : (contentConcat P n m β ν t).val.val * concatIdempotent P n m β ν =
      (contentConcat P n m β ν t).val.val := by
    rw [← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.corner_val_mul]
  rw [sum_psi_mul_contentConcat_single]
  split_ifs with hv
  · rw [← hv, hω₁, List.map_nil, List.prod_nil, mul_one, one_mul, habs]
  · rw [← habs, mul_assoc, mul_assoc, ← mul_assoc (concatIdempotent P n m β ν),
      concatIdempotent_mul_psi_prod_mul_concatIdempotent hdisj
        (by rw [hprod v v.property]; exact v.property)
        (by rw [hprod v v.property]; exact fun hv₁ ↦ hv (Subtype.ext hv₁.symm)), mul_zero]

include h hβ hν in
/-- **Matrices of size a binomial coefficient.** For contents `β` and `ν` of heights `n` and `m`
with pairwise disconnected colours, `R(β + ν)` is isomorphic to the algebra of square matrices of
size `(n + m).choose n` over `R(β) ⊗ R(ν)`. -/
theorem nonempty_algEquiv_matrix_choose :
    Nonempty ((isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner ≃ₐ[k]
      Matrix (Fin ((n + m).choose n)) (Fin ((n + m).choose n))
        ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)) := by
  classical
  exact ⟨(contentMatrixAlgEquiv P h hβ hν (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u)).trans
      (Matrix.reindexAlgEquiv k _
        (Finite.equivFinOfCardEq (card_isMinimalCosetRep_blockParabolicSet n m)))⟩

end Matrix

end TauCeti.KLR.QuiverHeckeAlgebra
