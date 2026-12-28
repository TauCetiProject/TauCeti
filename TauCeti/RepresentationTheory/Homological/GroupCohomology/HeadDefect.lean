/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The inhomogeneous differential with a fixed first argument

Subtract the action difference at the first argument from the
inhomogeneous differential. Upon fixing a second argument, the result
plus the corresponding expression one degree lower is symmetric in
commuting first and second arguments. This gives cancellation in the
alternating comparison with Koszul cochains.
-/

public noncomputable section

namespace inhomogeneousCochains

universe u

variable {k G : Type u} [CommRing k] [Monoid G] (A : Rep k G) {n : ℕ}

private theorem contract_zero_cons (x y : G) (g : Fin n → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons x (Fin.cons y g)) = Fin.cons (x * y) g := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp

private theorem contract_succ_cons (x : G) (g : Fin (n + 1) → G) (i : Fin (n + 1)) :
    Fin.contractNth i.succ (· * ·) (Fin.cons x g) =
      Fin.cons x (Fin.contractNth i (· * ·) g) := by
  funext j
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp
  · simp [Fin.contractNth]

/-- The residual terms of the inhomogeneous differential after subtracting
the action difference in the first argument. -/
@[expose] def headDefect (f : (Fin n → G) → A.V) (x : G) (g : Fin n → G) : A.V :=
  ((d A n).hom f) (Fin.cons x g) - (A.ρ x - 1) (f g)

@[simp]
theorem headDefect_zero (f : (Fin 0 → G) → A.V) (x : G) (g : Fin 0 → G) :
    headDefect A f x g = 0 := by
  simp [headDefect, d_hom_apply, Subsingleton.elim
    (Fin.contractNth (0 : Fin 1) (· * ·) (Fin.cons x g)) g, sub_eq_add_neg]

theorem headDefect_cons (f : (Fin (n + 1) → G) → A.V) (x y : G) (g : Fin n → G) :
    headDefect A f x (Fin.cons y g) + headDefect A (fun t ↦ f (Fin.cons x t)) y g =
      f (Fin.cons x g) + f (Fin.cons y g) - f (Fin.cons (x * y) g) := by
  simp only [headDefect, d_hom_apply, Fin.cons_zero, Fin.cons_succ, LinearMap.sub_apply,
    one_apply_eq_self]
  rw [Fin.sum_univ_succ, contract_zero_cons]
  simp only [contract_succ_cons, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul,
    Fin.val_succ, pow_succ _ (_ + 1), mul_neg, mul_one, Finset.sum_neg_distrib]
  abel

end inhomogeneousCochains
