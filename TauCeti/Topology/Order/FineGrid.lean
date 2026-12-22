/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Families of grids which become fine

A family of sets `S k` in a linear order becomes fine on `[a, b]` along a filter `l` if every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a point of `S k`. On the real line, the grids
whose mesh tends to `0` have this property.

In a second-countable order, countably many intervals `[c, d)` suffice to test this condition.
Hence a family which becomes fine along `l` already becomes fine along a coarser, countably
generated filter (`TauCeti.exists_isCountablyGenerated_eventually_inter_Ico_nonempty`). This reduces
convergence statements for arbitrary families of grids to the countably generated case, in which
the dominated convergence theorem applies.
-/

public section

open Filter Set

namespace TauCeti

/-- In a second-countable order, a family of sets which becomes fine on `[a, b]` along a filter `l`
becomes fine along a coarser, countably generated filter. -/
theorem exists_isCountablyGenerated_eventually_inter_Ico_nonempty {κ X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [SecondCountableTopology X] {l : Filter κ}
    {S : κ → Set X} {a b : X}
    (hS : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, (S k ∩ Ico c d).Nonempty) :
    ∃ l' : Filter κ, l ≤ l' ∧ l'.IsCountablyGenerated ∧
      ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l', (S k ∩ Ico c d).Nonempty := by
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set X)
  obtain ⟨D', -, hDc', hD'⟩ := exists_countable_subset_mem_closure_inter_Iic (univ : Set X)
  let P : Set (X × X) := {p ∈ D ×ˢ D' | a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have : Countable P := ((hDc.prod hDc').mono (sep_subset _ _)).to_subtype
  refine ⟨⨅ p : P, 𝓟 {k | (S k ∩ Ico p.val.1 p.val.2).Nonempty}, ?_, inferInstance, ?_⟩
  · exact le_iInf fun ⟨p, _, hap, hp, hpb⟩ ↦ le_principal_iff.2 (hS _ _ hap hp hpb)
  intro c d hac hcd hdb
  obtain ⟨x, hxd, hxD, hcx⟩ := mem_closure_iff.1 (hD c (mem_univ c)) _ isOpen_Iio hcd
  obtain ⟨y, hxy, hyD, hyd⟩ := mem_closure_iff.1 (hD' d (mem_univ d)) _ isOpen_Ioi hxd
  filter_upwards [mem_iInf_of_mem (⟨(x, y), ⟨hxD, hyD⟩, hac.trans hcx, hxy, hyd.trans hdb⟩ : P)
    (mem_principal_self _)] with k hk
  exact hk.mono (inter_subset_inter_right _ (Ico_subset_Ico hcx hyd))

end TauCeti
