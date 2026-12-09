/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.Tensor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-
Adapted from stages 09 and 12 of the unpublished DGAInfinity-11.1-remaining-milestones
formalisation by The Tau Ceti contributors.
-/

/-!
# The finite arrow basis and its reversed right dual

The dual generator at an arrow returns that arrow's coefficient at its source
vertex. Its left and right scalar actions are given by source and target respectively.
The ordered degree-two pairing consequently reads pairs of arrows in reverse order.
-/

public section

noncomputable section

open MulOpposite
open scoped TauCeti.BimoduleRightDual

namespace TauCeti.PathAlgebra.ArrowBimodule

universe w u v

variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]

local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q
local notation "J" => Σ a b : Q, a ⟶ b
local notation "D" => BimoduleRightDual S V
local notation "vOf" => arrow k Q
local notation "ε" => (fun i : Q ↦ (Pi.single i (1 : k) : S))

/-- Classical equality for vertices. -/
local instance arrowDualDecidableEqVertices : DecidableEq Q := Classical.decEq Q
/-- Classical equality for total arrows, including their endpoints. -/
local instance arrowDualDecidableEqArrows : DecidableEq J := Classical.decEq J

/-- The right dual generator at an arrow, with value supported at its source. -/
def dualArrow (a : J) : D where
  toFun x := coord k Q x a • ε a.1
  map_add' x y := add_smul (coord k Q x a) (coord k Q y a) (ε a.1)
  map_smul' s x := by
    ext i
    simp only [coord_op_smul, RingHom.id_apply, MulOpposite.smul_eq_mul_unop, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases h : i = a.1 <;> simp [h, mul_comm]

/-- A dual generator is supported at the source of the corresponding arrow. -/
@[simp] theorem dualArrow_apply [d : DecidableEq Q] (a : J) (x : V) :
    dualArrow k Q a x = coord k Q x a • ε a.1 := by
  have hd : d = Classical.decEq Q := Subsingleton.elim _ _
  subst d
  rfl

/-- A dual generator is zero on the other arrows and a source idempotent on its own arrow. -/
theorem dualArrow_arrow [DecidableEq Q] [DecidableEq (Σ a b : Q, a ⟶ b)] (a b : J) :
    dualArrow k Q a (vOf b) = if a = b then ε a.1 else 0 := by
  by_cases h : a = b <;> simp [coord_arrow, h]

/-- The left action on a dual arrow uses the source of the original arrow. -/
theorem smul_dualArrow (s : S) (a : J) :
    s • dualArrow k Q a = s a.1 • dualArrow k Q a := by
  apply LinearMap.ext
  intro x
  ext i
  simp only [LinearMap.smul_apply, dualArrow_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  by_cases h : i = a.1 <;> simp [h]

/-- The right action on a dual arrow uses the target of the original arrow. -/
theorem op_smul_dualArrow (s : S) (a : J) :
    op s • dualArrow k Q a = s a.2.1 • dualArrow k Q a := by
  apply LinearMap.ext
  intro x
  rw [BimoduleRightDual.op_smul_apply, LinearMap.smul_apply, dualArrow_apply, dualArrow_apply]
  rw [coord_smul, mul_smul]

/-- The coefficient of a right form on an arrow is its value at the original source vertex. -/
def dualCoord (f : D) (a : J) : k := f (vOf a) a.1

/-- A dual coordinate reads the form at the arrow and then at its original source. -/
@[simp] theorem dualCoord_apply (f : D) (a : J) :
    dualCoord k Q f a = f (vOf a) a.1 := (rfl)

/-- The value of any right form on an arrow is supported at the arrow's source. -/
theorem apply_arrow [DecidableEq Q] (f : D) (a : J) :
    f (vOf a) = dualCoord k Q f a • ε a.1 := by
  have h : op (ε a.1) • vOf a = vOf a := by simp [op_smul_arrow]
  have hf := f.map_smul (op (ε a.1)) (vOf a)
  rw [h] at hf
  ext i
  have he := congrFun hf i
  simp only [MulOpposite.smul_eq_mul_unop, Pi.mul_apply, unop_op] at he
  simp only [dualCoord_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = a.1
  · simp [hi]
  · simpa [hi] using he

/-- The reversed arrow forms span the entire right bimodule dual, with explicit coefficients. -/
theorem sum_dualCoord_dualArrow [Fintype (Σ a b : Q, a ⟶ b)] (f : D) :
    ∑ a : J, dualCoord k Q f a • dualArrow k Q a = f := by
  apply LinearMap.ext
  intro x
  have he (a : J) : (∑ b : J, dualCoord k Q f b • dualArrow k Q b : D) (vOf a) = f (vOf a) := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [LinearMap.smul_apply, dualArrow_arrow, ite_eq_left rfl, apply_arrow k Q f a]
    · intro b _ h
      simp [LinearMap.smul_apply, h]
    · simp
  have hlinear (g : D) (c : k) (v : V) : g (c • v) = c • g v :=
    (g.restrictScalars k).map_smul c v
  rw [← sum_coord_smul_arrow k Q x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hlinear, hlinear, he]

variable [Finite (Σ a b : Q, a ⟶ b)]
/-- A finite enumeration of all arrows. -/
local instance arrowDualFintypeArrows : Fintype J := Fintype.ofFinite J

/-- Opposing coefficients interchanges the two vertex actions while preserving the
underlying `k`-semimodule on the arrow basis. -/
def dualCoordEquiv : D ≃ₗ[k] V where
  toFun f := fun a ↦ dualCoord k Q f a
  invFun x := ∑ a : J, coord k Q x a • dualArrow k Q a
  left_inv := sum_dualCoord_dualArrow k Q
  right_inv x := by
    funext a
    simp only [dualCoord_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [LinearMap.smul_apply, coord]
    · intro b _ h
      simp [LinearMap.smul_apply, h]
    · simp
  map_add' _ _ := by funext a; rfl
  map_smul' _ _ := by funext a; rfl

/-- The coordinate equivalence records each coefficient of the right form. -/
@[simp] theorem dualCoordEquiv_apply (f : D) (a : J) :
    (dualCoordEquiv k Q f) a = dualCoord k Q f a := (rfl)

/-- The dual coordinate equivalence sends each dual arrow to the corresponding unit vector. -/
@[simp] theorem dualCoordEquiv_dualArrow (a : J) :
    dualCoordEquiv k Q (dualArrow k Q a) = vOf a := by
  funext b
  rw [dualCoordEquiv_apply, dualCoord_apply]
  by_cases h : a = b <;> simp [h, coord_arrow, Ne.symm]

/-- Dual coordinates turn the left vertex action into the right action. -/
theorem dualCoordEquiv_smul (s : S) (f : D) :
    dualCoordEquiv k Q (s • f) = op s • dualCoordEquiv k Q f := by
  funext a
  simp only [coord_op_smul, unop_op, dualCoordEquiv_apply, dualCoord_apply, LinearMap.smul_apply,
    smul_eq_mul, Pi.mul_apply]

/-- Dual coordinates turn the right vertex action into the left action. -/
theorem dualCoordEquiv_op_smul (s : S) (f : D) :
    dualCoordEquiv k Q (op s • f) = s • dualCoordEquiv k Q f := by
  funext a
  simp only [coord_smul, dualCoordEquiv_apply, dualCoord_apply, BimoduleRightDual.op_smul_apply,
    smul_arrow]
  have h := (f.restrictScalars k).map_smul (s a.2.1) (vOf a)
  exact congrFun h a.1

/-- The inverse coordinate equivalence turns the arrow's left action into the dual right action. -/
theorem dualCoordEquiv_symm_smul (s : S) (x : V) :
    (dualCoordEquiv k Q).symm (s • x) = op s • (dualCoordEquiv k Q).symm x :=
  (dualCoordEquiv k Q).injective (by simp [dualCoordEquiv_op_smul])

/-- The inverse coordinate equivalence turns the arrow's right action into the dual left action. -/
theorem dualCoordEquiv_symm_op_smul (s : S) (x : V) :
    (dualCoordEquiv k Q).symm (op s • x) = s • (dualCoordEquiv k Q).symm x :=
  (dualCoordEquiv k Q).injective (by simp [dualCoordEquiv_smul])

end TauCeti.PathAlgebra.ArrowBimodule
