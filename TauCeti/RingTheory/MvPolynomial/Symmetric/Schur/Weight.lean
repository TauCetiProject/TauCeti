/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Evaluation of tableau weights

A weight monomial is a product over the cells of a tableau. At decreasing nonnegative inputs,
the monomial of the highest-weight tableau dominates all the others, including at inputs with
zero coordinates.
-/

public section

open Finset

namespace TauCeti.BoundedSSYT

variable {N : ℕ} {μ : YoungDiagram}

/-- The weight monomial is the product of the values assigned to the letters in each cell. -/
theorem prod_pow_weight_eq_prod_cells {M : Type*} [CommMonoid M]
    (T : BoundedSSYT N μ) (x : Fin N → M) :
    ∏ i, x i ^ T.weight i = ∏ c : μ.cells,
      x ⟨T.val c.val.1 c.val.2, T.entry_lt ((YoungDiagram.mem_cells _).mp c.property)⟩ := by
  let letter (c : μ.cells) : Fin N :=
    ⟨T.val c.val.1 c.val.2, T.entry_lt ((YoungDiagram.mem_cells _).mp c.property)⟩
  rw [← prod_fiberwise' univ letter x]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_const, weight_apply, SemistandardYoungTableau.content_apply]
  congr 1
  rw [← Finset.card_map (f := Function.Embedding.subtype (· ∈ μ.cells))]
  congr 1
  ext c
  simp [letter, Fin.ext_iff, and_comm]

/-- At nonnegative decreasing inputs every tableau weight monomial is at most the monomial
whose exponents are the row lengths. -/
theorem prod_pow_weight_le_prod_pow_rowLen {R : Type*} [CommMonoidWithZero R] [Preorder R]
    [PosMulMono R] (T : BoundedSSYT N μ) {x : Fin N → R}
    (hx : Antitone x) (h₀ : ∀ i, 0 ≤ x i) :
    ∏ i, x i ^ T.weight i ≤ ∏ i, x i ^ μ.rowLen i := by
  have hcell (c : μ.cells) : (c.val.1, c.val.2) ∈ μ :=
    (YoungDiagram.mem_cells _).mp c.property
  let row (c : μ.cells) : Fin N :=
    ⟨c.val.1, (SemistandardYoungTableau.le_entry T.val (hcell c)).trans_lt (T.entry_lt (hcell c))⟩
  have hrow (i : Fin N) : (univ.filter fun c ↦ row c = i).card = μ.rowLen i := by
    simp only [row, Fin.ext_iff]
    rw [μ.rowLen_eq_card, YoungDiagram.row, univ_eq_attach,
      filter_attach (fun c : ℕ × ℕ ↦ c.1 = ↑i), card_map, card_attach]
  rw [prod_pow_weight_eq_prod_cells]
  calc
    _ ≤ ∏ c : μ.cells, x (row c) :=
      prod_le_prod_of_nonneg_of_le (fun _ _ ↦ h₀ _) fun c _ ↦
        hx (Fin.le_def.mpr (SemistandardYoungTableau.le_entry T.val (hcell c)))
    _ = _ := by
      rw [← prod_fiberwise' univ row x]
      simp only [prod_const, hrow]

end TauCeti.BoundedSSYT
