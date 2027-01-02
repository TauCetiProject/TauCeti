/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Path

/-!
# Reversal and postcomposition of homotopy tracks

A homotopy traces a path at each point of its source. These paths vary jointly
continuously, so a loop of maps gives a continuous family of loops. Postcomposition
maps the tracks pointwise and commutes with reversal and concatenation. For families
with fixed endpoints, reversal also descends to homotopy classes.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Reversing a continuous family of paths twice gives the original family. -/
@[simp]
theorem pathSymm_pathSymm {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : X}
    (α : C(Y, Path x₀ x₁)) : α.pathSymm.pathSymm = α := by
  ext y
  simp

/-- Pointwise reversal preserves homotopy of continuous families of paths. -/
theorem Homotopic.pathSymm {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : X}
    {α β : C(Y, Path x₀ x₁)} (h : α.Homotopic β) : α.pathSymm.Homotopic β.pathSymm := by
  let r : C(Path x₀ x₁, Path x₁ x₀) := ⟨Path.symm, Path.continuous_symm⟩
  convert (ContinuousMap.Homotopic.refl r).comp h using 1 <;> ext y <;> simp [r]

namespace Homotopy

variable {Y : Type*} [TopologicalSpace Y] {f₀ f₁ f₂ : C(X, Y)}

/-- The paths traced by a homotopy vary continuously in the point and the time. -/
theorem continuous_uncurry_evalAt (F : Homotopy f₀ f₁) : Continuous ↿F.evalAt :=
  F.continuous.comp continuous_swap

/-- Postcomposition maps each path traced by a homotopy. -/
@[simp]
theorem evalAt_refl_comp {Z : Type*} [TopologicalSpace Z] (F : Homotopy f₀ f₁)
    (g : C(Y, Z)) (x : X) :
    ((Homotopy.refl g).comp F).evalAt x = (F.evalAt x).map g.continuous := by
  ext t
  simp

/-- Composing stationary homotopies gives the stationary homotopy of the composite. -/
@[simp]
theorem refl_comp_refl {Z : Type*} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (Homotopy.refl g).comp (.refl f) = .refl (g.comp f) := by
  ext
  simp

/-- Postcomposition preserves reversal of homotopies. -/
@[simp]
theorem refl_comp_symm {Z : Type*} [TopologicalSpace Z] (F : Homotopy f₀ f₁)
    (g : C(Y, Z)) :
    (Homotopy.refl g).comp F.symm = ((Homotopy.refl g).comp F).symm := by
  ext
  simp

/-- Postcomposition preserves concatenation of homotopies. -/
@[simp]
theorem refl_comp_trans {Z : Type*} [TopologicalSpace Z] (F : Homotopy f₀ f₁)
    (G : Homotopy f₁ f₂) (g : C(Y, Z)) :
    (Homotopy.refl g).comp (F.trans G) =
      ((Homotopy.refl g).comp F).trans ((Homotopy.refl g).comp G) := by
  ext ⟨t, x⟩
  rw [← evalAt_apply, ← evalAt_apply, evalAt_refl_comp, evalAt_trans, Path.map_trans,
    evalAt_trans, evalAt_refl_comp, evalAt_refl_comp]

end Homotopy

end ContinuousMap
