/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.OpenPartialHomeomorph.CoordMap

/-!
# Coordinates in a basis, centred at a point

For a finite basis `b` of a Hausdorff topological vector space `E` over a complete field, and a
point `c`, the coordinates of `x - c` in `b` are a homeomorphism from `E` to `ι → 𝕜`. In these
coordinates, the map which applies `φ` to the coordinate `j` and fixes the others is
`x ↦ x + (φ t - t) • b j`, where `t` is the coordinate `j` of `x - c`.

## Main declarations

* `Module.Basis.centeredCoords`: the homeomorphism, with its formula
  `Module.Basis.centeredCoords_apply` and that of its inverse,
  `Module.Basis.centeredCoords_symm_apply`.
* `Module.Basis.coordMap_centeredCoords_update`: the map which changes one coordinate.
-/

public section

noncomputable section

open Function

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
  [Finite ι]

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

/-- In the coordinates of the basis `b` centred at `c`, the map which applies `φ` to the coordinate
`j` and fixes the others moves each point `x` along `b j` by `φ t - t`, where `t` is the coordinate
`j` of `x - c`. -/
theorem coordMap_centeredCoords_update [DecidableEq ι] (b : Basis ι 𝕜 E) (c : E) (j : ι)
    (φ : 𝕜 → 𝕜) (x : E) :
    (b.centeredCoords c).toOpenPartialHomeomorph.coordMap (update (fun _ => id) j φ) x =
      x + (φ (b.repr (x - c) j) - b.repr (x - c) j) • b j := by
  refine (b.centeredCoords c).injective (funext fun i => ?_)
  have h := OpenPartialHomeomorph.apply_coordMap
    (χ := (b.centeredCoords c).toOpenPartialHomeomorph) (φ := update (fun _ => id) j φ) (x := x)
    (by simp) i
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, centeredCoords_apply] at h ⊢
  rw [h, add_sub_right_comm, map_add, map_smul, repr_self, add_apply, smul_apply]
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simp [hi]

end Module.Basis
