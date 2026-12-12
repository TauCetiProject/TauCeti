/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Minimizers of continuous maps

For a continuous map `f : C(X, α)` into an order-closed space, the set `{s | ∀ t, f s ≤ f t}` of
its minimizers is closed. On a locally compact space `X`, the pairs `(f, s)` of a map and a
minimizer form a closed subset of `C(X, α) × X`, and so do the triples of a real map, a tolerance
`ε` and an `ε`-minimizer. On a compact space `X`, projecting along `X` then shows that
approximate minimizers of maps converging to `f` converge to the set of minimizers of `f`.

## Main results

* `ContinuousMap.isClosed_setOf_forall_apply_le`: the minimizers of a continuous map form a closed
  set.
* `ContinuousMap.isClosed_setOf_forall_le`, `ContinuousMap.isClosed_setOf_forall_le_add`: the
  minimizer relation and the approximate minimizer relation are closed.
* `ContinuousMap.tendsto_nhdsSet_setOf_forall_le`: approximate minimizers of maps converging to
  `f` converge to the set of minimizers of `f`.
-/

public section

open Filter Set Topology

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The minimizers of a continuous map into an order-closed space form a closed set. -/
theorem isClosed_setOf_forall_apply_le {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] (f : C(X, α)) : IsClosed {s | ∀ t, f s ≤ f t} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le f.continuous continuous_const

/-- On a locally compact space, the pairs of a continuous map and a minimizer of the map form a
closed set. -/
theorem isClosed_setOf_forall_le [LocallyCompactSpace X] {α : Type*} [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] :
    IsClosed {p : C(X, α) × X | ∀ t, p.1 p.2 ≤ p.1 t} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le continuous_eval
    (continuous_eval.comp (continuous_fst.prodMk continuous_const))

/-- On a locally compact space, the triples of a real continuous map, a tolerance `ε` and an
`ε`-minimizer of the map form a closed set. -/
theorem isClosed_setOf_forall_le_add [LocallyCompactSpace X] :
    IsClosed {p : (C(X, ℝ) × ℝ) × X | ∀ t, p.1.1 p.2 ≤ p.1.1 t + p.1.2} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le (continuous_eval.comp
    (continuous_fst.fst.prodMk continuous_snd))
    ((continuous_eval.comp (continuous_fst.fst.prodMk continuous_const)).add continuous_fst.snd)

/-- **Approximate minimizers converge to the minimizers.** On a compact space, if continuous maps
`h a` converge to `f` and `u a` is an `ε a`-minimizer of `h a`, with `ε a → 0`, then `u a`
converges to the set of minimizers of `f`. -/
theorem tendsto_nhdsSet_setOf_forall_le [CompactSpace X] [LocallyCompactSpace X] {β : Type*}
    {l : Filter β} {h : β → C(X, ℝ)} {f : C(X, ℝ)} (hh : Tendsto h l (𝓝 f)) {ε : β → ℝ}
    (hε : Tendsto ε l (𝓝 0)) {u : β → X} (hu : ∀ a t, h a (u a) ≤ h a t + ε a) :
    Tendsto u l (𝓝ˢ {s | ∀ t, f s ≤ f t}) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.2 fun V ⟨hV, hMV⟩ ↦ ?_
  -- The maps and tolerances admitting an approximate minimizer outside `V` form a closed set.
  set C := Prod.fst ''
    ({p : (C(X, ℝ) × ℝ) × X | ∀ t, p.1.1 p.2 ≤ p.1.1 t + p.1.2} ∩ {p | p.2 ∈ Vᶜ})
  have hC : IsClosed C := isClosedMap_fst_of_compactSpace _
    (isClosed_setOf_forall_le_add.inter (hV.isClosed_compl.preimage continuous_snd))
  have hf : (f, (0 : ℝ)) ∈ Cᶜ := by
    rintro ⟨⟨⟨f', e⟩, s⟩, ⟨hs, hsV⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hsV (hMV fun t ↦ by simpa using hs t)
  filter_upwards [(hh.prodMk_nhds hε).eventually (hC.isOpen_compl.mem_nhds hf)] with a ha
  by_contra hua
  exact ha ⟨((h a, ε a), u a), ⟨hu a, hua⟩, rfl⟩

end ContinuousMap
