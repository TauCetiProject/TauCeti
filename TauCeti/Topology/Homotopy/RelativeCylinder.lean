/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# The boundary of a relative cylinder

The relative cylinder over a pair `(W, D)` is the pair `(W × [0, 1], ∂)` with boundary
`∂ = W × {0, 1} ∪ D × [0, 1]` (`TauCeti.relativeCylinderBoundary`). It is the pair whose relative
groups, in a cohomology theory, are those of `(W, D)` shifted by one degree. This file has the basic
facts on this subset, and the two inclusions of `W` as its ends (`TauCeti.relativeCylinderEnd`).
-/

public section

open scoped unitInterval

namespace TauCeti

variable {W W' : Type*} {D : Set W} {D' : Set W'}

/-- The **boundary of the relative cylinder** over a pair `(W, D)`: the subset
`W × {0, 1} ∪ D × I` of the cylinder `W × I`. -/
def relativeCylinderBoundary (D : Set W) : Set (W × I) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D}

@[simp]
theorem mem_relativeCylinderBoundary {p : W × I} :
    p ∈ relativeCylinderBoundary D ↔ p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ D :=
  Iff.rfl

/-- The points with parameter `0` are in the boundary of the relative cylinder. -/
theorem prod_zero_mem_relativeCylinderBoundary (w : W) : (w, 0) ∈ relativeCylinderBoundary D :=
  .inl rfl

/-- The points with parameter `1` are in the boundary of the relative cylinder. -/
theorem prod_one_mem_relativeCylinderBoundary (w : W) : (w, 1) ∈ relativeCylinderBoundary D :=
  .inr (.inl rfl)

variable [TopologicalSpace W] [TopologicalSpace W']

/-- The boundary of the relative cylinder over a closed subspace is closed. -/
theorem isClosed_relativeCylinderBoundary (hD : IsClosed D) :
    IsClosed (relativeCylinderBoundary D) := by
  simp only [relativeCylinderBoundary, Set.ofPred_or]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union (hD.preimage continuous_fst))

/-- A map of pairs induces a map of relative cylinders. -/
theorem mapsTo_prodMap_relativeCylinderBoundary {f : C(W, W')} (hf : Set.MapsTo f D D') :
    Set.MapsTo (f.prodMap (.id I)) (relativeCylinderBoundary D) (relativeCylinderBoundary D') :=
  fun _ ↦ Or.imp_right (Or.imp_right fun h ↦ hf h)

/-- Reversing the parameter preserves the boundary of the relative cylinder. -/
theorem mapsTo_prodMap_symm_relativeCylinderBoundary :
    Set.MapsTo (ContinuousMap.prodMap (.id W) ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (relativeCylinderBoundary D) (relativeCylinderBoundary D) := by
  rintro ⟨w, t⟩ (rfl | rfl | h)
  exacts [.inr (.inl unitInterval.symm_zero), .inl unitInterval.symm_one, .inr (.inr h)]

/-- The inclusion `w ↦ (w, t)` of `W` into the boundary of the relative cylinder, at an end
`t ∈ {0, 1}`. -/
-- The body is exposed: the projection to `W` after this inclusion is literally the identity, and
-- statements about bundles pulled back along both maps use this.
@[expose]
def relativeCylinderEnd (D : Set W) (t : I) (ht : t = 0 ∨ t = 1) :
    C(W, relativeCylinderBoundary D) :=
  ⟨fun w ↦ ⟨(w, t), mem_relativeCylinderBoundary.2 (or_assoc.1 (.inl ht))⟩, by fun_prop⟩

end TauCeti
