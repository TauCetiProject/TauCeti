/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.Homotopy.Cube.Concatenation
public import TauCeti.Topology.Homotopy.RelativeCylinder
public import TauCeti.Topology.MetricSpace.Isometry.Basic

import TauCeti.Data.Set.Function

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

/-- The boundary of the relative cube over `(X, X)` is the whole cube `X × [0, 1]ⁿ`. -/
@[simp]
theorem relativeCubeBoundary_univ : relativeCubeBoundary n (Set.univ : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ .inl (Set.mem_univ _)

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

/-- If `f` is a bijection from `X ∖ V` onto `Y ∖ Z`, then its product with the identity of the cube
is a bijection from the complement of the boundary of the relative cube over `(X, V)` onto the
difference of the boundaries of the relative cubes over `Y` and `Z`. -/
theorem bijOn_prodMap_relativeCubeBoundary [TopologicalSpace X] {X' : Type u'} [TopologicalSpace X']
    {V : Set X} {Y Z : Set X'} {f : C(X, X')} (hf : Set.BijOn f Vᶜ (Y \ Z)) :
    Set.BijOn (f.prodMap (.id (Fin n → unitInterval))) (relativeCubeBoundary n V)ᶜ
      (relativeCubeBoundary n Y \ relativeCubeBoundary n Z) := by
  have hV : (relativeCubeBoundary n V)ᶜ = Vᶜ ×ˢ (Cube.boundary (Fin n))ᶜ :=
    Set.ext fun p ↦ by simp
  have hYZ : relativeCubeBoundary n Y \ relativeCubeBoundary n Z =
      (Y \ Z) ×ˢ (Cube.boundary (Fin n))ᶜ := Set.ext fun p ↦ by simp; tauto
  rw [hV, hYZ]
  exact hf.prodMap (Set.bijOn_id _)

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

/-- The projection of `X × [0, 1]⁰` to `X` is a map of pairs. -/
theorem mapsTo_prodUnique_relativeCubeBoundary [TopologicalSpace X] :
    Set.MapsTo (Homeomorph.prodUnique X (Fin 0 → unitInterval)).toContinuousMap
      (relativeCubeBoundary 0 Y) Y :=
  fun p hp ↦ prodUnique_symm_mem_relativeCubeBoundary_iff.1 <|
    ((Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm_apply_apply p).symm ▸ hp

/-- Reversing a coordinate preserves the boundary of the relative cube. -/
theorem mapsTo_cubeSymmAt_relativeCubeBoundary [TopologicalSpace X] (j : Fin n) :
    Set.MapsTo (cubeSymmAt j (.id (X × (Fin n → unitInterval)))) (relativeCubeBoundary n Y)
      (relativeCubeBoundary n Y) := by
  intro p hp
  rw [cubeSymmAt_apply, mem_relativeCubeBoundary]
  rcases mem_relativeCubeBoundary.1 hp with hp | ⟨i, hi⟩
  · exact .inl hp
  · refine .inr ⟨i, ?_⟩
    by_cases h : i = j
    · subst h
      simpa [or_comm] using hi
    · simpa [h] using hi

/-- The homeomorphism `(x, t) ↦ (x, fun _ ↦ t)` of `X × [0, 1]` with `X × [0, 1]¹` is a map of pairs
from the relative cylinder over `(X, Y)` to the relative `1`-cube. -/
theorem mapsTo_prodMap_funUnique_symm_relativeCylinderBoundary [TopologicalSpace X] :
    Set.MapsTo ((ContinuousMap.id X).prodMap
        (Homeomorph.funUnique (Fin 1) unitInterval).symm.toContinuousMap)
      (relativeCylinderBoundary Y) (relativeCubeBoundary 1 Y) := fun p hp ↦ by
  rw [mem_relativeCubeBoundary_succ]
  simpa [Cube.boundary_eq_empty] using hp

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

/-- Splitting off the last coordinate turns its reversal into that of the cylinder parameter. -/
theorem cubeSplitLastSubset_comp_cubeSymmAt_last :
    (cubeSplitLastSubset n Y).comp (cubeSymmAt (Fin.last n) (.id _)) =
      (ContinuousMap.prodMap (.id _) ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
        (cubeSplitLastSubset n Y) :=
  ContinuousMap.ext fun p ↦ by simp [cubeSymmAt_apply, Fin.init_def]

/-- Away from the boundaries, the inclusion `Y × [0, 1]ⁿ⁺¹ → (Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ) × [0, 1]`
is a bijection. -/
theorem bijOn_cubeSplitLastSubset {Z : Set X} :
    Set.BijOn (cubeSplitLastSubset n Y) (relativeCubeBoundary (n + 1) (Subtype.val ⁻¹' Z))ᶜ
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))ᶜ := by
  have hpre : cubeSplitLastSubset n Y ⁻¹'
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))ᶜ =
        (relativeCubeBoundary (n + 1) (Subtype.val ⁻¹' Z))ᶜ :=
    Set.ext fun _ ↦ not_congr cubeSplitLastSubset_mem_relativeCylinderBoundary_iff
  rw [← hpre, Set.bijOn_preimage_iff]
  refine ⟨fun p _ q _ h ↦ ?_, ?_⟩
  · refine (Subtype.val_injective.prodMap Function.injective_id) <|
      (cubeSplitLast X n).injective ?_
    simpa using congrArg (subsetCylinderInclusion _) h
  · rintro ⟨⟨⟨x, c⟩, hx⟩, t⟩ h
    have hxY : x ∈ Y := (mem_relativeCubeBoundary.1 hx).resolve_right fun h' ↦
      h (by simp [h'])
    exact ⟨(⟨x, hxY⟩, Fin.snoc c t), by simp⟩

end SplitLast

end TauCeti
