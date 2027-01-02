/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Coordinates around the diagonal

A chart `φ : M → H` with values in a topological additive group gives coordinates on `M × M` near
the diagonal: `(x, y) ↦ (x, -φ x + φ y)`. The first coordinate is the first point, and the diagonal
of the domain of `φ` is sent to the zero section. No differentiability is involved.

## Main definitions

* `OpenPartialHomeomorph.diagonalCoordinates`: the coordinates on `M × M` given by a chart `φ`.

## References

* J. Milnor, *Microbundles, Part I*, Topology 3 (1964), 53–80, §2.
* Ported from `Novikov/TopologicalPontryagin.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {M H : Type*} [TopologicalSpace M] [TopologicalSpace H] [AddGroup H]
  [IsTopologicalAddGroup H] (φ : OpenPartialHomeomorph M H)

/-- The coordinates `(x, y) ↦ (x, -φ x + φ y)` on `M × M` given by a chart `φ`, with source the
square of the source of `φ`. -/
def diagonalCoordinates : OpenPartialHomeomorph (M × M) (M × H) :=
  ((φ.prod φ).transHomeomorph (Homeomorph.shearAddRight H).symm).trans
    (φ.symm.prod (OpenPartialHomeomorph.refl H))

@[simp]
theorem diagonalCoordinates_source : φ.diagonalCoordinates.source = φ.source ×ˢ φ.source := by
  ext z
  simp only [diagonalCoordinates, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source,
    OpenPartialHomeomorph.refl_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true,
    OpenPartialHomeomorph.symm_source, and_iff_left_iff_imp]
  intro h
  simpa [Homeomorph.shearAddRight_symm_coe] using φ.map_source h.1

@[simp]
theorem diagonalCoordinates_apply {z : M × M} (hz : z.1 ∈ φ.source) :
    φ.diagonalCoordinates z = (z.1, -φ z.1 + φ z.2) := by
  simp [diagonalCoordinates, Homeomorph.shearAddRight_symm_coe, φ.left_inv hz]

@[simp]
theorem diagonalCoordinates_symm_apply {w : M × H} (hw : w.1 ∈ φ.source) :
    φ.diagonalCoordinates.symm w = (w.1, φ.symm (φ w.1 + w.2)) := by
  simp [diagonalCoordinates, Homeomorph.shearAddRight_coe, φ.left_inv hw]

@[simp]
theorem mem_diagonalCoordinates_target {w : M × H} :
    w ∈ φ.diagonalCoordinates.target ↔ w.1 ∈ φ.source ∧ φ w.1 + w.2 ∈ φ.target := by
  constructor
  · intro hw
    have hmem := φ.diagonalCoordinates.map_target hw
    rw [diagonalCoordinates_source] at hmem
    have hright := φ.diagonalCoordinates.right_inv hw
    rw [φ.diagonalCoordinates_apply hmem.1] at hright
    have h₁ := congrArg Prod.fst hright
    have h₂ := congrArg Prod.snd hright
    dsimp only at h₁ h₂
    refine ⟨h₁ ▸ hmem.1, ?_⟩
    rw [← h₁, ← h₂, add_neg_cancel_left]
    exact φ.map_source hmem.2
  · rintro ⟨h₁, h₂⟩
    have hmem : (w.1, φ.symm (φ w.1 + w.2)) ∈ φ.diagonalCoordinates.source := by
      rw [diagonalCoordinates_source]
      exact ⟨h₁, φ.map_target h₂⟩
    have h := φ.diagonalCoordinates.map_source hmem
    rwa [φ.diagonalCoordinates_apply h₁, φ.right_inv h₂, neg_add_cancel_left] at h

end OpenPartialHomeomorph
