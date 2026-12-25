/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.Bases

/-!
# Pointwise convergence of equicontinuous families along countably generated filters

On a separable space, pointwise convergence of an equicontinuous family to a continuous function can
be tested on a countable dense set. Hence a family that converges pointwise along some filter
converges pointwise along a larger, countably generated filter
(`Equicontinuous.exists_isCountablyGenerated_forall_tendsto`). Results that need a countably
generated filter, such as dominated convergence, therefore apply to equicontinuous families along
arbitrary filters.
-/

public section

open Filter TopologicalSpace
open scoped Topology

/-- If an equicontinuous family on a separable space converges pointwise to a continuous function
along `l`, it does so along a countably generated filter `l'` with `l ≤ l'`. -/
theorem Equicontinuous.exists_isCountablyGenerated_forall_tendsto {ι X α : Type*}
    [TopologicalSpace X] [SeparableSpace X] [UniformSpace α] [FirstCountableTopology α]
    {l : Filter ι} {F : ι → X → α} {f : X → α} (hF : Equicontinuous F) (hf : Continuous f)
    (h : ∀ x, Tendsto (F · x) l (𝓝 (f x))) :
    ∃ l' : Filter ι, l'.IsCountablyGenerated ∧ l ≤ l' ∧ ∀ x, Tendsto (F · x) l' (𝓝 (f x)) := by
  obtain ⟨D, hD, hDd⟩ := exists_countable_dense X
  have : Countable D := hD.to_subtype
  refine ⟨⨅ d : D, comap (F · d) (𝓝 (f d)), inferInstance,
    le_iInf fun d ↦ (h d).le_comap, fun x ↦ ?_⟩
  exact (hF x).tendsto_of_mem_closure hf.continuousAt.continuousWithinAt
    (fun d hd ↦ tendsto_comap.mono_left (iInf_le _ (⟨d, hd⟩ : D))) (hDd x)
