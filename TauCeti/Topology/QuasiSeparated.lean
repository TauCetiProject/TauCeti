/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.QuasiSeparated

/-!
# Finite intersections in quasi-separated sets

A set `s` in a topological space is quasi-separated if the intersection of two quasi-compact open
subsets of `s` is quasi-compact. This file extends the condition to nonempty finite families.
Mathlib has the statement for a quasi-separated space; here only `s` is quasi-separated, as for a
quasi-separated open subset of a scheme which is not quasi-separated.

## Main results

* `IsQuasiSeparated.isCompact_sInter_of_nonempty`: the intersection of a nonempty finite set of
  quasi-compact open subsets of a quasi-separated set is quasi-compact.
-/

public section

/-- The intersection of a nonempty finite set of quasi-compact open subsets of a quasi-separated set
is quasi-compact. -/
theorem IsQuasiSeparated.isCompact_sInter_of_nonempty {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsQuasiSeparated s) {S : Set (Set X)} (hf : S.Finite) (hne : S.Nonempty)
    (hsub : ∀ t ∈ S, t ⊆ s) (ho : ∀ t ∈ S, IsOpen t) (hc : ∀ t ∈ S, IsCompact t) :
    IsCompact (⋂₀ S) := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert t S _ hf ih =>
    simp only [Set.forall_mem_insert] at hsub ho hc
    obtain rfl | ⟨u, hu⟩ := S.eq_empty_or_nonempty
    · simpa using hc.1
    rw [Set.sInter_insert]
    exact hs _ _ hsub.1 ho.1 hc.1 ((Set.sInter_subset_of_mem hu).trans (hsub.2 u hu))
      (hf.isOpen_sInter ho.2) (ih ⟨u, hu⟩ hsub.2 ho.2 hc.2)
