/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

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
    [ZeroLEOneClass R] [PosMulMono R] (T : BoundedSSYT N μ) {x : Fin N → R}
    (hx : Antitone x) (h₀ : ∀ i, 0 ≤ x i) :
    ∏ i, x i ^ T.weight i ≤ ∏ i, x i ^ μ.rowLen i := by
  let H : BoundedSSYT N μ := ⟨SemistandardYoungTableau.highestWeight μ, fun i j hij ↦ by
    rw [SemistandardYoungTableau.highestWeight_apply, ite_eq_left hij]
    exact (SemistandardYoungTableau.le_entry T.val hij).trans_lt (T.entry_lt hij)⟩
  have hH (i : Fin N) : H.weight i = μ.rowLen i := by simp [H]
  simp_rw [← hH, prod_pow_weight_eq_prod_cells]
  refine prod_le_prod₀ (fun _ _ ↦ h₀ _) fun c _ ↦ hx ?_
  have hc := (YoungDiagram.mem_cells _).mp c.property
  exact Fin.le_def.mpr (by simpa [H, SemistandardYoungTableau.highestWeight_apply, hc] using
    SemistandardYoungTableau.le_entry T.val hc)

end TauCeti.BoundedSSYT
