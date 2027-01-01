/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinates in a basis, centred at a point

For a finite basis `b` of a Hausdorff topological vector space `E` over a complete field, and a
point `c`, the coordinates of `x - c` in `b` are a homeomorphism from `E` to `ι → 𝕜`.

## Main declarations

* `Module.Basis.centeredCoords`: the homeomorphism, with its formula
  `Module.Basis.centeredCoords_apply` and that of its inverse,
  `Module.Basis.centeredCoords_symm_apply`.
-/

public section

noncomputable section

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
  [Fintype ι]

/-- The coordinates `x ↦ (b.repr (x - c) i)ᵢ` in the basis `b`, centred at `c`. -/
def centeredCoords (b : Basis ι 𝕜 E) (c : E) : E ≃ₜ (ι → 𝕜) :=
  (Homeomorph.subRight c).trans b.equivFunL.toHomeomorph

@[simp]
theorem centeredCoords_apply (b : Basis ι 𝕜 E) (c x : E) (i : ι) :
    b.centeredCoords c x i = b.repr (x - c) i := by
  simp [centeredCoords]

@[simp]
theorem centeredCoords_symm_apply (b : Basis ι 𝕜 E) (c : E) (y : ι → 𝕜) :
    (b.centeredCoords c).symm y = b.equivFun.symm y + c := by
  rw [Homeomorph.symm_apply_eq]
  ext i
  rw [centeredCoords_apply, add_sub_cancel_right, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

end Module.Basis
