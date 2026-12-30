/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Locally uniform convergence along a countably generated filter

On a weakly locally compact, σ-compact space, locally uniform convergence to a space whose
uniformity is countably generated is a countable family of conditions: uniform closeness on the
members of a compact exhaustion, for the members of an antitone basis of the uniformity. So
locally uniform convergence along any filter `l` already holds along a countably generated filter
coarser than `l`. This reduces statements about arbitrary filters to statements about sequences.

## Main results

* `TendstoLocallyUniformly.exists_isCountablyGenerated_tendstoLocallyUniformly`: a
  countably generated filter coarser than `l` along which the convergence still holds.
-/

public section

open Filter Set
open scoped Uniformity

/-- **Locally uniform convergence along a countably generated filter.** If `F i → f` locally
uniformly along `l`, on a weakly locally compact, σ-compact space and with values in a space whose
uniformity is countably generated, then the convergence holds along a countably generated filter
`l'` coarser than `l`. -/
theorem TendstoLocallyUniformly.exists_isCountablyGenerated_tendstoLocallyUniformly {ι α β : Type*}
    [TopologicalSpace α] [WeaklyLocallyCompactSpace α] [SigmaCompactSpace α] [UniformSpace β]
    [(𝓤 β).IsCountablyGenerated] {F : ι → α → β} {f : α → β} {l : Filter ι}
    (h : TendstoLocallyUniformly F f l) :
    ∃ l' : Filter ι, l'.IsCountablyGenerated ∧ l ≤ l' ∧ TendstoLocallyUniformly F f l' := by
  let K := CompactExhaustion.choice α
  obtain ⟨V, hV⟩ := (𝓤 β).exists_antitone_basis
  refine ⟨⨅ p : ℕ × ℕ, 𝓟 {i | ∀ z ∈ K p.1, (f z, F i z) ∈ V p.2}, inferInstance,
    le_iInf fun p ↦ le_principal_iff.2 (h.tendstoUniformlyOn (K.isCompact p.1) _ (hV.mem p.2)),
    fun U hU z ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.exists_mem_nhds z
  obtain ⟨m, hm⟩ := hV.mem_iff.1 hU
  exact ⟨K n, hn, mem_iInf_of_mem (n, m) fun i hi y hy ↦ hm (hi y hy)⟩
