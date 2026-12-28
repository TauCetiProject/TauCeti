/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
import TauCeti.Data.Set.Image

/-!
# Injective paths with the same range

Two injective paths from `x` to `y` with the same range are the same path up to an increasing change
of time, provided that one of them is an embedding of the unit interval. In a Hausdorff space every
injective path is one. So in a Hausdorff space an arc from `x` to `y`, the range of an injective
path, determines its parametrization up to an increasing bijection of the unit interval.

## Main results

* `Path.existsUnique_orderIso_of_isEmbedding`: if `γ` is an embedding and `δ` is an injective path
  with the same ends that stays in the range of `γ`, then `δ = γ ∘ φ` for a unique increasing
  bijection `φ` of the unit interval.
* `Path.existsUnique_orderIso_of_range_subset`: the same for injective paths in a Hausdorff space.
-/

public section

open Function Set Topology

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Let `γ` and `δ` be paths from `x` to `y`, where `γ` is an embedding and `δ` is injective. If `δ`
stays in the range of `γ`, then `δ = γ ∘ φ` for a unique increasing bijection `φ` of the unit
interval. In particular `γ` and `δ` have the same range. -/
theorem existsUnique_orderIso_of_isEmbedding (γ : Path x y) {δ : Path x y}
    (hγ : IsEmbedding γ) (hδ : Injective δ) (h : range δ ⊆ range γ) :
    ∃! φ : unitInterval ≃o unitInterval, ∀ t, δ t = γ (φ t) := by
  obtain ⟨φ, hφδ, hu⟩ := hγ.injective.existsUnique_comp_eq_of_range_subset h
  have hφ (t) : γ (φ t) = δ t := congrFun hφδ t
  have hc : Continuous φ := hγ.continuous_iff.2 (hφδ ▸ δ.continuous)
  have hinj : Injective φ := .of_comp (f := γ) (hφδ ▸ hδ)
  have h0 : φ 0 = 0 := hγ.injective (by rw [hφ, γ.source, δ.source])
  have h1 : φ 1 = 1 := hγ.injective (by rw [hφ, γ.target, δ.target])
  have hmono : StrictMono φ := hc.strictMono_of_inj_boundedOrder
    (by rw [bot_eq_zero, h0]; exact unitInterval.nonneg') hinj
  have hsurj : Surjective φ := fun s ↦ intermediate_value_univ 0 1 hc
    (by rw [h0, h1]; exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩)
  have he := StrictMono.coe_orderIsoOfSurjective φ hmono hsurj
  exact ⟨hmono.orderIsoOfSurjective φ hsurj, fun t ↦ by rw [he, hφ],
    fun ψ hψ ↦ DFunLike.ext' ((hu ψ (funext fun t ↦ (hψ t).symm)).trans he.symm)⟩

/-- **An arc from `x` to `y` has one parametrization, up to an increasing change of time.** In a
Hausdorff space let `γ` and `δ` be injective paths from `x` to `y`. If `δ` stays in the range of
`γ`, then `δ = γ ∘ φ` for a unique increasing bijection `φ` of the unit interval. In particular `γ`
and `δ` have the same range. -/
theorem existsUnique_orderIso_of_range_subset [T2Space X] (γ : Path x y) {δ : Path x y}
    (hγ : Injective γ) (hδ : Injective δ) (h : range δ ⊆ range γ) :
    ∃! φ : unitInterval ≃o unitInterval, ∀ t, δ t = γ (φ t) :=
  existsUnique_orderIso_of_isEmbedding γ (γ.continuous.isClosedEmbedding hγ).isEmbedding hδ h

end Path
