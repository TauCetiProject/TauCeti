/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# One-point compactifications of punctured compact spaces

When `{x₀}` is closed in `K` (in particular, in any `T₁` space), the punctured subspace
`{x : K // x ≠ x₀}` embeds openly into `K` (`TauCeti.isOpenEmbedding_complSingleton`) with
complement `{x₀}` (`TauCeti.notMem_range_complSingleton_iff`). When `K` is compact Hausdorff,
Mathlib's `OnePoint.equivOfIsEmbeddingOfRangeEq` identifies `OnePoint {x : K // x ≠ x₀}`
homeomorphically with `K` by sending `∞` to `x₀` (`TauCeti.onePointComplSingletonHomeomorph`),
including when `K` is a singleton or `x₀` is isolated.

Conversely, every space `X` is homeomorphic to the complement of `∞` in `OnePoint X`
(`OnePoint.homeomorphNeInfty`).
-/

public section

open Topology OnePoint

namespace OnePoint

variable (X : Type*) [TopologicalSpace X]

/-- Every space `X` is homeomorphic to the complement of `∞` in its one-point compactification, by
the inclusion `x ↦ x`. -/
noncomputable def homeomorphNeInfty : X ≃ₜ {y : OnePoint X // y ≠ ∞} :=
  (isOpenEmbedding_coe.isEmbedding.codRestrict {y | y ≠ ∞} coe_ne_infty).toHomeomorphOfSurjective
    fun ⟨_, hy⟩ ↦ (ne_infty_iff_exists.1 hy).imp fun _ hx ↦ Subtype.ext hx

variable {X}

/-- `homeomorphNeInfty X` sends `x` to `x`. -/
@[simp]
theorem coe_homeomorphNeInfty_apply (x : X) : (homeomorphNeInfty X x : OnePoint X) = x := (rfl)

/-- The inverse of `homeomorphNeInfty X` sends a point of `OnePoint X` other than `∞` to itself. -/
@[simp]
theorem coe_homeomorphNeInfty_symm_apply (y : {y : OnePoint X // y ≠ ∞}) :
    ((homeomorphNeInfty X).symm y : OnePoint X) = y := by
  rw [← coe_homeomorphNeInfty_apply, Homeomorph.apply_symm_apply]

end OnePoint

namespace TauCeti

/-- The punctured-space inclusion `{x : K // x ≠ x₀} → K` omits only `x₀`. -/
theorem notMem_range_complSingleton_iff {K : Type*} (x₀ y : K) :
    y ∉ Set.range (Subtype.val : {x : K // x ≠ x₀} → K) ↔ y = x₀ := by
  simp

/-- When `{x₀}` is closed in `K` (in particular, in a `T₁` space), the punctured-space inclusion
`{x : K // x ≠ x₀} → K` is an open embedding. -/
theorem isOpenEmbedding_complSingleton {K : Type*} [TopologicalSpace K] (x₀ : K)
    (hx₀ : IsClosed ({x₀} : Set K)) : IsOpenEmbedding (Subtype.val : {x : K // x ≠ x₀} → K) :=
  hx₀.isOpen_compl.isOpenEmbedding_subtypeVal

section Hausdorff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Every compact Hausdorff space `K` is canonically homeomorphic to the one-point extension
`OnePoint {x : K // x ≠ x₀}` of the complement of any point `x₀ : K`, with `∞` sent to `x₀`
(including when `K` is a singleton or `x₀` is isolated). -/
noncomputable def onePointComplSingletonHomeomorph (x₀ : K) : OnePoint {x : K // x ≠ x₀} ≃ₜ K :=
  equivOfIsEmbeddingOfRangeEq x₀ Subtype.val Topology.IsEmbedding.subtypeVal <| by
    ext x
    simp

/-- `onePointComplSingletonHomeomorph x₀` sends a finite point `x` to `x.1`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_apply_coe (x₀ : K) (x : {x : K // x ≠ x₀}) :
    onePointComplSingletonHomeomorph x₀ x = x.val := (rfl)

/-- `onePointComplSingletonHomeomorph x₀` sends `∞` to `x₀`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_apply_infty (x₀ : K) :
    onePointComplSingletonHomeomorph x₀ ∞ = x₀ := (rfl)

/-- The inverse of `onePointComplSingletonHomeomorph x₀` sends `x₀` to `∞`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_symm_apply_self (x₀ : K) :
    (onePointComplSingletonHomeomorph x₀).symm x₀ = ∞ := by
  rw [Homeomorph.symm_apply_eq]
  rfl

/-- Away from `x₀`, the inverse of `onePointComplSingletonHomeomorph x₀` embeds `x` into
`OnePoint {x : K // x ≠ x₀}`. -/
theorem onePointComplSingletonHomeomorph_symm_apply_of_ne {x₀ x : K} (hx : x ≠ x₀) :
    (onePointComplSingletonHomeomorph x₀).symm x = (⟨x, hx⟩ : {x : K // x ≠ x₀}) := by
  rw [Homeomorph.symm_apply_eq]
  rfl

/-- On a punctured point `x : {x : K // x ≠ x₀}`, `(onePointComplSingletonHomeomorph x₀).symm x.1`
recovers `x`. -/
@[simp]
theorem onePointComplSingletonHomeomorph_symm_apply_coe (x₀ : K) (x : {x : K // x ≠ x₀}) :
    (onePointComplSingletonHomeomorph x₀).symm x.val = x :=
  onePointComplSingletonHomeomorph_symm_apply_of_ne x.property

end Hausdorff

end TauCeti
