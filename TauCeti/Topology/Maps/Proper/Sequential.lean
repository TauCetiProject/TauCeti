/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.CountablyCompact
import TauCeti.Topology.Maps.Proper.Basic

/-!
# A sequential criterion for proper maps

A continuous map `f : X → Y` from a second-countable space to a Fréchet–Urysohn space, for instance
a first-countable one, is proper exactly when every sequence of `X` whose image converges to a point
`y` has a subsequence converging to a point of the fibre over `y`. Neither space has to be
Hausdorff, so the criterion applies to quotients whose separation properties are not known, such as
moduli spaces.

The condition on sequences makes `f` a closed map with sequentially compact fibres, and a
sequentially compact subset of a hereditarily Lindelöf space is compact.

## Main results

* `IsProperMap.of_forall_exists_subseq_tendsto`: the criterion for properness.
* `TauCeti.isProperMap_iff_forall_exists_subseq_tendsto`: the characterization of proper maps.
-/

public section

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- **A sequential criterion for properness.** A continuous map from a hereditarily Lindelöf space
to a Fréchet–Urysohn space is proper if every sequence whose image converges to a point `y` has a
subsequence converging to a point of the fibre over `y`. -/
theorem IsProperMap.of_forall_exists_subseq_tendsto [HereditarilyLindelofSpace X]
    [FrechetUrysohnSpace Y] (hf : Continuous f)
    (h : ∀ (u : ℕ → X) (y : Y), Tendsto (f ∘ u) atTop (𝓝 y) →
      ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ f x = y ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hf, fun C hC ↦ ?_, fun y ↦ ?_⟩
  · refine isClosed_of_closure_subset fun y hy ↦ ?_
    obtain ⟨v, hv, hvy⟩ := mem_closure_iff_seq_limit.1 hy
    choose u huC huv using hv
    obtain ⟨φ, x, -, hx, hux⟩ := h u y (by rwa [show f ∘ u = v from funext huv])
    exact ⟨x, hC.mem_of_tendsto hux (Eventually.of_forall fun k ↦ huC _), hx⟩
  · have hseq : IsSeqCompact (f ⁻¹' {y}) := fun u hu ↦ by
      obtain ⟨φ, x, hφ, hx, hux⟩ := h u y (by
        rw [show f ∘ u = fun _ ↦ y from funext hu]
        exact tendsto_const_nhds)
      exact ⟨x, hx, φ, hφ, hux⟩
    exact IsLindelof.isCompact hseq.isCountablyCompact (HereditarilyLindelofSpace.isLindelof _)

namespace TauCeti

/-- **Proper maps in terms of sequences.** A map from a second-countable space to a Fréchet–Urysohn
space is proper if and only if it is continuous and every sequence whose image converges to a point
`y` has a subsequence converging to a point of the fibre over `y`. -/
theorem isProperMap_iff_forall_exists_subseq_tendsto [SecondCountableTopology X]
    [FrechetUrysohnSpace Y] :
    IsProperMap f ↔ Continuous f ∧ ∀ (u : ℕ → X) (y : Y), Tendsto (f ∘ u) atTop (𝓝 y) →
      ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ f x = y ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  ⟨fun hf ↦ ⟨hf.continuous, fun _ _ hy ↦ hf.exists_subseq_tendsto hy⟩,
    fun h ↦ .of_forall_exists_subseq_tendsto h.1 h.2⟩

end TauCeti
