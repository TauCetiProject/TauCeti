/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Augmentation
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Coordinates

/-!
# Kernels of arrow maps modulo the square of the arrow ideal

Multiplication by an outgoing arrow detects precisely the stationary path coefficient
in its source projective. Its kernel is therefore the kernel of the vertex augmentation,
regardless of how many arrows enter the source.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- An outgoing arrow kills exactly the kernel of the vertex augmentation at its source. -/
theorem arrowMap_hom_apply_eq_zero_iff_rightVertexAugmentation_hom_apply_eq_zero
    {j l : Q} (b : j ⟶ l) (x : rightProjective k 2 j) :
    (arrowMap k 2 b).hom x = 0 ↔ (rightVertexAugmentation k 2 j).hom x = 0 := by
  rw [rightVertexAugmentation_hom_apply_eq_zero_iff_repr_eq_zero k 2 (Nat.zero_lt_succ 1),
    ← Submodule.coe_eq_zero, ← unop_eq_zero_iff, unop_val_arrowMap_hom_apply, arrowClass_mul,
    smul_arrowClass_eq_zero_iff k 2 (Nat.lt_succ_self 1)]

/-- If the middle vertex has a unique incoming arrow, its shifted image is the kernel
of every outgoing arrow map. -/
theorem exact_arrowMap_arrowMap {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    [Subsingleton ((s : Q) × (s ⟶ j))] :
    Function.Exact ((shiftFunctor 1).map (arrowMap k 2 a)).hom (arrowMap k 2 b).hom := by
  rw [hom_shiftFunctor_map]
  intro x
  rw [arrowMap_hom_apply_eq_zero_iff_rightVertexAugmentation_hom_apply_eq_zero]
  exact exact_arrowMap_rightVertexAugmentation k 2 a x

end TauCeti.PathAlgebra.Truncation.Two
