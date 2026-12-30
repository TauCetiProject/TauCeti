/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.RepresentationTheory.Species.Relabel
-- The public matrix characterization needs finite indices. The definition does not.
import all Mathlib.LinearAlgebra.Matrix.Symmetrizable

/-!
# Valuations and the Cartan matrix of a species

The two ranks of an arrow are recorded in source–target order. Each rank contributes
to the row of its own vertex, so arrows in either direction contribute to each entry.
A loop contributes both ranks to the diagonal. Thus the usual generalized Cartan
matrices occur exactly for loopless species. Weights balancing the two ranks on
each arrow symmetrize the matrix, even for an infinite set of vertices.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, §§2, 7
(arXiv:1109.2107v1, §§1, 6). We use the row vertex as the denominator in the
Cartan formula following Definition 6.11 of the preprint.
-/

public noncomputable section

open Module

namespace TauCeti.Species

variable {ι κ : Type*} (S : Species ι)

/-- The relative valuation of the arrow from `i` to `j`, right rank at the source
and left rank at the target. An absent arrow has both ranks zero. -/
def valuation (i j : ι) : ℕ × ℕ :=
  (finrank (S.D i)ᵐᵒᵖ (S.M i j), finrank (S.D j) (S.M i j))

@[simp]
theorem valuation_fst (i j : ι) :
    (S.valuation i j).1 = finrank (S.D i)ᵐᵒᵖ (S.M i j) := (rfl)

@[simp]
theorem valuation_snd (i j : ι) :
    (S.valuation i j).2 = finrank (S.D j) (S.M i j) := (rfl)

/-- The valuation detects absence of the directed arrow, including a loop. -/
@[simp]
theorem valuation_eq_zero_iff (i j : ι) :
    S.valuation i j = 0 ↔ Subsingleton (S.M i j) := by
  simp only [valuation, Prod.mk_eq_zero, finrank_eq_zero_iff_of_free, and_self]

/-- Pulling back a species pulls back both ranks of every arrow. -/
@[simp]
theorem valuation_comap (f : κ → ι) (i j : κ) :
    (S.comap f).valuation i j = S.valuation (f i) (f j) := (rfl)

variable [DecidableEq ι]

/-- The Cartan matrix, with the two ranks at `i` of the arrows between `i` and `j`
subtracted from the corresponding entry of twice the identity. -/
def cartanMatrix : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ (if i = j then 2 else 0) -
    ((S.valuation i j).1 + (S.valuation j i).2 : ℕ)

theorem cartanMatrix_apply (i j : ι) :
    S.cartanMatrix i j = (if i = j then 2 else 0) -
      ((S.valuation i j).1 + (S.valuation j i).2 : ℕ) := (rfl)

/-- Weights balancing each directed valuation symmetrize the Cartan entries.
The weights may vanish, and arrows in both directions are allowed. -/
theorem mul_cartanMatrix_of_valuation_balance {d : ι → ℕ}
    (h : ∀ i j, d i * (S.valuation i j).1 = d j * (S.valuation i j).2) (i j : ι) :
    (d i : ℤ) * S.cartanMatrix i j = (d j : ℤ) * S.cartanMatrix j i := by
  by_cases hij : i = j
  · subst j
    rfl
  rw [cartanMatrix_apply, cartanMatrix_apply, if_neg hij, if_neg (Ne.symm hij),
    zero_sub, zero_sub, mul_neg, mul_neg, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.mul_add, Nat.mul_add, h i j, h j i, Nat.add_comm]

/-- Positive weights balancing the relative valuations give a positive symmetrizer. -/
theorem isPosSymmetrizable_cartanMatrix_of_valuation_balance {d : ι → ℕ}
    (h : ∀ i j, d i * (S.valuation i j).1 = d j * (S.valuation i j).2)
    (hd : ∀ i, 0 < d i) : S.cartanMatrix.IsPosSymmetrizable :=
  ⟨fun i ↦ d i, fun i ↦ Int.natCast_pos.mpr (hd i), S.mul_cartanMatrix_of_valuation_balance h⟩

/-- A diagonal entry is two exactly at a vertex without loops. -/
@[simp]
theorem cartanMatrix_apply_self_eq_two_iff (i : ι) :
    S.cartanMatrix i i = 2 ↔ Subsingleton (S.M i i) := by
  rw [cartanMatrix_apply, ite_eq_left rfl, sub_eq_self, Nat.cast_eq_zero, Nat.add_eq_zero_iff]
  simp [finrank_eq_zero_iff_of_free]

/-- A zero off-diagonal entry detects absence of arrows in both directions. -/
theorem cartanMatrix_apply_eq_zero_iff {i j : ι} (h : i ≠ j) :
    S.cartanMatrix i j = 0 ↔ Subsingleton (S.M i j) ∧ Subsingleton (S.M j i) := by
  rw [cartanMatrix_apply, ite_eq_right h, zero_sub, neg_eq_zero, Nat.cast_eq_zero,
    Nat.add_eq_zero_iff]
  simp [finrank_eq_zero_iff_of_free]

/-- The generalized Cartan condition is equivalent to looplessness. -/
theorem isGeneralizedCartan_cartanMatrix_iff :
    S.cartanMatrix.IsGeneralizedCartan ↔ ∀ i, Subsingleton (S.M i i) := by
  refine ⟨fun h i ↦ (S.cartanMatrix_apply_self_eq_two_iff i).mp (h.diag i), fun h ↦ ?_⟩
  refine ⟨fun i ↦ (S.cartanMatrix_apply_self_eq_two_iff i).mpr (h i), ?_, ?_⟩
  · intro i j hij
    rw [cartanMatrix_apply, ite_eq_right hij]
    exact sub_nonpos.mpr (Int.natCast_nonneg _)
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    rw [cartanMatrix_apply_eq_zero_iff _ hij, cartanMatrix_apply_eq_zero_iff _ (Ne.symm hij),
      and_comm]

/-- Restricting to a full subquiver takes the corresponding principal submatrix. -/
theorem cartanMatrix_comap [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f) :
    (S.comap f).cartanMatrix = S.cartanMatrix.submatrix f f := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanMatrix_apply, hf.eq_iff, valuation_comap]

end TauCeti.Species
