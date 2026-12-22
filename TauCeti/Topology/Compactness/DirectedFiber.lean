/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Compact

/-!
# Fibres of a directed family of closed sets

Let `P i ⊆ Y × X` be a downward directed family of closed sets, with `X` compact. If the fibre over
`y₀` of the intersection of the family lies in an open set `U ⊆ X`, then for one index `i` the
fibres of `P i` over all points near `y₀` lie in `U`
(`TauCeti.exists_eventually_preimage_prodMk_subset_of_directed`). For a single closed set this is
`IsClosed.eventually_preimage_prodMk_subset`.
-/

public section

open Set Topology

namespace TauCeti

/-- **Fibres of a directed family of closed sets.** For a downward directed family of closed subsets
`P i` of `Y × X`, with `X` compact, if the fibre over `y₀` of `⋂ i, P i` lies in an open set `U`,
then for some `i` the fibres of `P i` over all points near `y₀` lie in `U`. -/
theorem exists_eventually_preimage_prodMk_subset_of_directed {X Y ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [Nonempty ι] {P : ι → Set (Y × X)}
    (hdir : Directed (· ⊇ ·) P) (hcl : ∀ i, IsClosed (P i)) {U : Set X} (hU : IsOpen U) {y₀ : Y}
    (hy₀ : Prod.mk y₀ ⁻¹' ⋂ i, P i ⊆ U) :
    ∃ i, ∀ᶠ y in 𝓝 y₀, Prod.mk y ⁻¹' P i ⊆ U := by
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace (V := fun i ↦ Prod.mk y₀ ⁻¹' P i)
    (fun i j ↦ (hdir i j).imp fun _ h ↦ h.imp (preimage_mono ·) (preimage_mono ·))
    (fun i ↦ (hcl i).preimage (by fun_prop))
    (hU.mem_nhdsSet.2 (by simpa only [preimage_iInter] using hy₀))
  exact ⟨i, (hcl i).eventually_preimage_prodMk_subset isCompact_univ
    (.of_forall fun _ ↦ subset_univ _) hU hi⟩

end TauCeti
