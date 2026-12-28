/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Relative cylinders and their boundaries

The relative cylinder over a pair `(W, D)` is the pair `(W × [0, 1], ∂)` with boundary
`∂ = W × {0, 1} ∪ D × [0, 1]` (`TauCeti.relativeCylinderBoundary`). It is the pair whose relative
groups, in a cohomology theory, are those of `(W, D)` shifted by one degree. This file has the basic
facts on this subset, and the two inclusions of `W` as its ends (`TauCeti.relativeCylinderEnd`).

For subsets `Z ⊆ Y` of `X`, the cone boundary `Z × [0, 1] ∪ X × {0} ∪ Y × {1}` in `X × [0, 1]`
(`TauCeti.coneBoundary`) lies between the boundary of the relative cylinder over `(Y, Z)`, along the
inclusion `Y × [0, 1] → X × [0, 1]` (`TauCeti.subsetCylinderInclusion`), and that over `(X, Z)`. The
connecting map of the triple `(X, Y, Z)` is constructed from it.

## Main definitions

* `TauCeti.relativeCylinderBoundary`: the subset `W × {0, 1} ∪ D × [0, 1]` of `W × [0, 1]`.
* `TauCeti.cylinderEnd`, `TauCeti.relativeCylinderEnd`: the inclusion `w ↦ (w, t)` of `W` in the
  cylinder, and, for `t ∈ {0, 1}`, in the boundary of the relative cylinder.
* `TauCeti.subsetCylinderInclusion`: the inclusion of the cylinder on a subspace.
* `TauCeti.coneBoundary`: the subset `Z × [0, 1] ∪ X × {0} ∪ Y × {1}` of `X × [0, 1]`.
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
theorem mk_zero_mem_relativeCylinderBoundary (w : W) : (w, 0) ∈ relativeCylinderBoundary D :=
  .inl rfl

/-- The points with parameter `1` are in the boundary of the relative cylinder. -/
theorem mk_one_mem_relativeCylinderBoundary (w : W) : (w, 1) ∈ relativeCylinderBoundary D :=
  .inr (.inl rfl)

variable [TopologicalSpace W] [TopologicalSpace W']

/-- The boundary of the relative cylinder over a closed subspace is closed. -/
theorem isClosed_relativeCylinderBoundary (hD : IsClosed D) :
    IsClosed (relativeCylinderBoundary D) := by
  simp only [relativeCylinderBoundary, Set.ofPred_or]
  exact (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union (hD.preimage continuous_fst))

/-- The boundary of the relative cylinder over a closed subspace of a compact space is compact. -/
theorem compactSpace_relativeCylinderBoundary [CompactSpace W] (hD : IsClosed D) :
    CompactSpace (relativeCylinderBoundary D) :=
  isCompact_iff_compactSpace.1 (isClosed_relativeCylinderBoundary hD).isCompact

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

variable (W) in
/-- The inclusion `w ↦ (w, t)` of `W` in the cylinder `W × I` at the parameter `t`. -/
-- The body is exposed: the projection to `W` after this inclusion is literally the identity, and
-- statements about bundles pulled back along both maps use this.
@[expose]
def cylinderEnd (t : I) : C(W, W × I) :=
  (ContinuousMap.id W).prodMk (.const W t)

@[simp]
theorem cylinderEnd_apply (t : I) (w : W) : cylinderEnd W t w = (w, t) := (rfl)

/-- The inclusion `w ↦ (w, t)` of `W` into the boundary of the relative cylinder, at an end
`t ∈ {0, 1}`. -/
-- The body is exposed for the same reason as that of `TauCeti.cylinderEnd`.
@[expose]
def relativeCylinderEnd (D : Set W) (t : I) (ht : t = 0 ∨ t = 1) :
    C(W, relativeCylinderBoundary D) :=
  ⟨fun w ↦ ⟨(w, t), mem_relativeCylinderBoundary.2 (or_assoc.1 (.inl ht))⟩, by fun_prop⟩

@[simp]
theorem relativeCylinderEnd_apply (t : I) (ht : t = 0 ∨ t = 1) (w : W) :
    (relativeCylinderEnd D t ht w : W × I) = (w, t) := (rfl)

/-- The end of the relative cylinder, as a map to the whole cylinder. -/
@[simp]
theorem subtypeVal_comp_relativeCylinderEnd (t : I) (ht : t = 0 ∨ t = 1) :
    (ContinuousMap.subtypeVal _).comp (relativeCylinderEnd D t ht) = cylinderEnd W t := (rfl)

/-- The inclusion `D × I → W × I` of the cylinder on a subspace `D` of `W`. -/
-- The body is exposed: the projection to `W` after this inclusion is literally the projection to
-- `D` followed by the inclusion, and statements about bundles pulled back along both maps use this.
@[expose]
def subsetCylinderInclusion (D : Set W) : C(D × I, W × I) :=
  (ContinuousMap.subtypeVal D).prodMap (.id _)

@[simp]
theorem subsetCylinderInclusion_apply (p : D × I) : subsetCylinderInclusion D p = (p.1.val, p.2) :=
  (rfl)

section ConeBoundary

variable {X : Type*} {Y Z : Set X}

/-- The **cone boundary** of subsets `Y` and `Z` of `X`: the subset
`Z × I ∪ X × {0} ∪ Y × {1}` of `X × I`. -/
def coneBoundary (Y Z : Set X) : Set (X × I) :=
  {p | p.2 = 0 ∨ p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z}

@[simp]
theorem mem_coneBoundary {p : X × I} :
    p ∈ coneBoundary Y Z ↔ p.2 = 0 ∨ p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z := Iff.rfl

/-- The cone boundary is contained in the boundary of the relative cylinder over `(X, Z)`. -/
theorem coneBoundary_subset_relativeCylinderBoundary :
    coneBoundary Y Z ⊆ relativeCylinderBoundary Z :=
  fun _ h ↦ mem_relativeCylinderBoundary.2 <|
    (mem_coneBoundary.1 h).imp_right (Or.imp_left And.right)

variable [TopologicalSpace X]

/-- The cone boundary of closed subspaces is closed. -/
theorem isClosed_coneBoundary (hY : IsClosed Y) (hZ : IsClosed Z) : IsClosed (coneBoundary Y Z) :=
  (isClosed_singleton.preimage continuous_snd).union (((hY.preimage continuous_fst).inter
    (isClosed_singleton.preimage continuous_snd)).union (hZ.preimage continuous_fst))

/-- A point of `Y × I` is in the boundary of the relative cylinder over `(Y, Z)` exactly when it is
in the cone boundary. -/
theorem subsetCylinderInclusion_mem_coneBoundary_iff {p : Y × I} :
    subsetCylinderInclusion Y p ∈ coneBoundary Y Z ↔
      p ∈ relativeCylinderBoundary (Subtype.val ⁻¹' Z) := by
  simp

theorem mapsTo_subsetCylinderInclusion_coneBoundary :
    Set.MapsTo (subsetCylinderInclusion Y) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))
      (coneBoundary Y Z) :=
  fun _ ↦ subsetCylinderInclusion_mem_coneBoundary_iff.2

theorem mapsTo_cylinderEnd_one_coneBoundary : Set.MapsTo (cylinderEnd X 1) Y (coneBoundary Y Z) :=
  fun _ h ↦ mem_coneBoundary.2 (.inr (.inl ⟨h, rfl⟩))

end ConeBoundary

end TauCeti
