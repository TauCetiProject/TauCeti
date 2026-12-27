/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.Homotopy.RelativeCylinder
public import TauCeti.Topology.MetricSpace.Isometry.Basic

import TauCeti.Topology.Homotopy.Cube.Basic

/-!
# The boundary of a relative cube

The relative `n`-cube over a pair `(X, Y)` is the pair `(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)`
(`TauCeti.relativeCubeBoundary`). Its relative groups, in a cohomology theory, are those of `(X, Y)`
shifted by `n` degrees. The relative `(n + 1)`-cube is the relative cylinder over the relative
`n`-cube, along the homeomorphism that splits off the last coordinate
(`TauCeti.mem_relativeCubeBoundary_succ`).

## Main definitions

* `TauCeti.relativeCubeBoundary`: the subset `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`.
* `TauCeti.cubeSplitLast`: the homeomorphism `X × [0, 1]ⁿ⁺¹ ≃ (X × [0, 1]ⁿ) × [0, 1]`.
* `TauCeti.cubeSplitLastSubset`: the inclusion of `Y × [0, 1]ⁿ⁺¹` in the cylinder on
  `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`.
* `TauCeti.cubeReverseLast`: the self-map of `X × [0, 1]ⁿ⁺¹` that reverses the last coordinate.
-/

public section

namespace TauCeti

universe u u'

/-- The subset `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`. -/
def relativeCubeBoundary {X : Type u} (n : ℕ) (Y : Set X) : Set (X × (Fin n → unitInterval)) :=
  {p | p.1 ∈ Y ∨ p.2 ∈ Cube.boundary (Fin n)}

section Cube

variable {X : Type u} {n : ℕ} {Y Z : Set X}

@[simp]
theorem mem_relativeCubeBoundary {p : X × (Fin n → unitInterval)} :
    p ∈ relativeCubeBoundary n Y ↔ p.1 ∈ Y ∨ p.2 ∈ Cube.boundary (Fin n) := Iff.rfl

theorem relativeCubeBoundary_mono (h : Z ⊆ Y) :
    relativeCubeBoundary n Z ⊆ relativeCubeBoundary n Y :=
  fun _ ↦ Or.imp_left fun hp ↦ h hp

/-- Splitting off the last coordinate of the cube: `Y × [0, 1]ⁿ⁺¹ ∪ X × ∂[0, 1]ⁿ⁺¹` is
`B × [0, 1] ∪ (X × [0, 1]ⁿ) × {0, 1}`, for `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`. -/
theorem mem_relativeCubeBoundary_succ {p : X × (Fin (n + 1) → unitInterval)} :
    p ∈ relativeCubeBoundary (n + 1) Y ↔
      ((p.1, Fin.init p.2), p.2 (Fin.last n)) ∈
        relativeCylinderBoundary (relativeCubeBoundary n Y) := by
  rw [mem_relativeCubeBoundary, ← Fin.snoc_init_self p.2, Cube.snoc_mem_boundary_iff]
  simp only [mem_relativeCubeBoundary, mem_relativeCylinderBoundary, Fin.init_snoc, Fin.snoc_last]
  tauto

theorem isClosed_relativeCubeBoundary [TopologicalSpace X] (hY : IsClosed Y) :
    IsClosed (relativeCubeBoundary n Y) :=
  (hY.preimage continuous_fst).union (Cube.isClosed_boundary.preimage continuous_snd)

/-- The boundary of the relative cube over a closed subspace of a compact space is compact. -/
theorem compactSpace_relativeCubeBoundary [TopologicalSpace X] [CompactSpace X]
    (hY : IsClosed Y) : CompactSpace (relativeCubeBoundary n Y) :=
  isCompact_iff_compactSpace.1 (isClosed_relativeCubeBoundary hY).isCompact

theorem mapsTo_prodMap_relativeCubeBoundary [TopologicalSpace X] {X' : Type u'}
    [TopologicalSpace X'] {Y' : Set X'} {f : C(X, X')} (hf : Set.MapsTo f Y Y') :
    Set.MapsTo (f.prodMap (.id (Fin n → unitInterval))) (relativeCubeBoundary n Y)
      (relativeCubeBoundary n Y') :=
  fun _ ↦ Or.imp_left fun hp ↦ hf hp

/-- The homeomorphism `x ↦ (x, default)` of `X` with `X × [0, 1]⁰` identifies `Y` with the boundary
of the relative `0`-cube. -/
theorem prodUnique_symm_mem_relativeCubeBoundary_iff [TopologicalSpace X] {x : X} :
    (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm x ∈ relativeCubeBoundary 0 Y ↔ x ∈ Y := by
  have h : ((Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm x).1 = x :=
    (Homeomorph.prodUnique X (Fin 0 → unitInterval)).apply_symm_apply x
  simp [Cube.boundary_eq_empty, h]

/-- The homeomorphism `x ↦ (x, default)` of `X` with `X × [0, 1]⁰` is a map of pairs. -/
theorem mapsTo_prodUnique_symm_relativeCubeBoundary [TopologicalSpace X] :
    Set.MapsTo (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm.toContinuousMap Y
      (relativeCubeBoundary 0 Y) :=
  fun _ ↦ prodUnique_symm_mem_relativeCubeBoundary_iff.2

end Cube

section SplitLast

variable (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The homeomorphism `X × [0, 1]ⁿ⁺¹ ≃ (X × [0, 1]ⁿ) × [0, 1]` that splits off the last coordinate
of the cube. -/
def cubeSplitLast :
    X × (Fin (n + 1) → unitInterval) ≃ₜ (X × (Fin n → unitInterval)) × unitInterval :=
  ((Homeomorph.refl X).prodCongr (Fin.initLastIsometry unitInterval n).toHomeomorph).trans
    (Homeomorph.prodAssoc _ _ _).symm

variable {X n}

@[simp]
theorem cubeSplitLast_apply (p : X × (Fin (n + 1) → unitInterval)) :
    cubeSplitLast X n p = ((p.1, Fin.init p.2), p.2 (Fin.last n)) :=
  -- `Homeomorph.prodAssoc` only moves the brackets, by definition.
  congrArg (fun q ↦ ((p.1, q.1), q.2)) (Fin.initLastIsometry_apply p.2)

@[simp]
theorem cubeSplitLast_symm_apply (p : (X × (Fin n → unitInterval)) × unitInterval) :
    (cubeSplitLast X n).symm p = (p.1.1, Fin.snoc p.1.2 p.2) := by
  simp [Homeomorph.symm_apply_eq]

variable (Y : Set X) (n)

/-- For `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`, the inclusion `Y × [0, 1]ⁿ⁺¹ → B × [0, 1]` that splits off
the last coordinate of the cube. -/
def cubeSplitLastSubset :
    C(Y × (Fin (n + 1) → unitInterval), relativeCubeBoundary n Y × unitInterval) :=
  ⟨fun p ↦ (⟨(p.1.val, Fin.init p.2), .inl p.1.property⟩, p.2 (Fin.last n)),
    by unfold Fin.init; fun_prop⟩

@[simp]
theorem cubeSplitLastSubset_apply (p : Y × (Fin (n + 1) → unitInterval)) :
    cubeSplitLastSubset n Y p =
      (⟨(p.1.val, Fin.init p.2), mem_relativeCubeBoundary.2 (.inl p.1.property)⟩,
        p.2 (Fin.last n)) := (rfl)

theorem subsetCylinderInclusion_comp_cubeSplitLastSubset :
    (subsetCylinderInclusion (relativeCubeBoundary n Y)).comp (cubeSplitLastSubset n Y) =
      (cubeSplitLast X n).toContinuousMap.comp ((ContinuousMap.subtypeVal Y).prodMap (.id _)) :=
  ContinuousMap.ext fun p ↦ by simp

variable {Y n}

theorem cubeSplitLastSubset_mem_relativeCylinderBoundary_iff {Z : Set X}
    {p : Y × (Fin (n + 1) → unitInterval)} :
    cubeSplitLastSubset n Y p ∈
        relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z) ↔
      p ∈ relativeCubeBoundary (n + 1) (Subtype.val ⁻¹' Z) := by
  rw [mem_relativeCubeBoundary_succ]
  simp

theorem mapsTo_cubeSplitLastSubset {Z : Set X} :
    Set.MapsTo (cubeSplitLastSubset n Y) (relativeCubeBoundary (n + 1) (Subtype.val ⁻¹' Z))
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z)) :=
  fun _ ↦ cubeSplitLastSubset_mem_relativeCylinderBoundary_iff.2

variable (X n) in
/-- The self-map of `X × [0, 1]ⁿ⁺¹` that reverses the last coordinate of the cube. -/
def cubeReverseLast :
    C(X × (Fin (n + 1) → unitInterval), X × (Fin (n + 1) → unitInterval)) :=
  ⟨fun p ↦ (p.1, Fin.snoc (Fin.init p.2) (unitInterval.symm (p.2 (Fin.last n)))),
    by unfold Fin.init; fun_prop⟩

@[simp]
theorem cubeReverseLast_apply (p : X × (Fin (n + 1) → unitInterval)) :
    cubeReverseLast X n p =
      (p.1, Fin.snoc (Fin.init p.2) (unitInterval.symm (p.2 (Fin.last n)))) := (rfl)

/-- Reversing the last coordinate preserves the boundary of the relative cube. -/
theorem mapsTo_cubeReverseLast :
    Set.MapsTo (cubeReverseLast X n) (relativeCubeBoundary (n + 1) Y)
      (relativeCubeBoundary (n + 1) Y) := fun p hp ↦ by
  rw [mem_relativeCubeBoundary_succ] at hp ⊢
  simpa using mapsTo_prodMap_symm_relativeCylinderBoundary hp

/-- Splitting off the last coordinate turns its reversal into that of the cylinder parameter. -/
theorem cubeSplitLastSubset_comp_cubeReverseLast :
    (cubeSplitLastSubset n Y).comp (cubeReverseLast Y n) =
      (ContinuousMap.prodMap (.id _) ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
        (cubeSplitLastSubset n Y) :=
  ContinuousMap.ext fun p ↦ by simp

/-- Away from the boundaries, the inclusion `Y × [0, 1]ⁿ⁺¹ → (Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ) × [0, 1]`
is a bijection. -/
theorem bijOn_cubeSplitLastSubset {Z : Set X} :
    Set.BijOn (cubeSplitLastSubset n Y) (relativeCubeBoundary (n + 1) (Subtype.val ⁻¹' Z))ᶜ
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))ᶜ := by
  refine ⟨fun _ h h' ↦ h (cubeSplitLastSubset_mem_relativeCylinderBoundary_iff.1 h'),
    fun p _ q _ h ↦ ?_, ?_⟩
  · refine (Subtype.val_injective.prodMap Function.injective_id) <|
      (cubeSplitLast X n).injective ?_
    simpa using congrArg (subsetCylinderInclusion _) h
  · rintro ⟨⟨⟨x, c⟩, hx⟩, t⟩ h
    have hxY : x ∈ Y := (mem_relativeCubeBoundary.1 hx).resolve_right fun h' ↦
      h (by simp [h'])
    have hp : cubeSplitLastSubset n Y (⟨x, hxY⟩, Fin.snoc c t) = (⟨(x, c), hx⟩, t) := by simp
    exact ⟨_, fun h' ↦ h (hp ▸ mapsTo_cubeSplitLastSubset h'), hp⟩

end SplitLast

end TauCeti
