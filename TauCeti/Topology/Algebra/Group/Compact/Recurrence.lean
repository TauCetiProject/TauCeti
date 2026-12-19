/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Uniform recurrence of powers in a compact group

In a compact topological group `G`, for every neighbourhood `U` of `1` there is a bound `N` such
that every element `g` has a power `g ^ n` in `U` with `1 ≤ n ≤ N`. Mathlib's
`mapClusterPt_one_atTop_pow` says that `1` is a limit point of the powers of each `g`, so the
open sets `{g | g ^ n ∈ interior U}` with `n ≥ 1` cover `G`; finitely many of them do, which
gives a bound that does not depend on `g`.

## Main results

* `TauCeti.exists_forall_exists_pow_mem_of_mem_nhds_one`: uniform recurrence of powers, with its
  additive version `TauCeti.exists_forall_exists_nsmul_mem_of_mem_nhds_zero`.
-/

public section

open Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Uniform recurrence after an arbitrary cutoff. The upper bound works simultaneously
for all elements of the compact group. -/
@[to_additive /-- Uniform recurrence of multiples after an arbitrary cutoff, with a bound
independent of the element of the compact additive group. -/]
theorem exists_forall_exists_pow_mem_Icc_of_mem_nhds_one {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (m : ℕ) : ∃ N : ℕ, ∀ g : G, ∃ n ∈ Finset.Icc m N, g ^ n ∈ U := by
  have hcover : (Set.univ : Set G) ⊆ ⋃ n : ℕ, {g | g ^ (n + m) ∈ interior U} := fun g _ ↦ by
    obtain ⟨n, hn, hg⟩ := (((mapClusterPt_one_atTop_pow g).frequently
      (interior_mem_nhds.2 hU)).and_eventually (Filter.eventually_ge_atTop m)).exists
    exact Set.mem_iUnion.2 ⟨n - m, by rwa [Set.mem_ofPred_eq, Nat.sub_add_cancel hg]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun n ↦ isOpen_interior.preimage (continuous_pow (n + m))) hcover
  refine ⟨s.sup id + m, fun g ↦ ?_⟩
  obtain ⟨n, hn, hg⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ g))
  exact ⟨n + m, Finset.mem_Icc.2
    ⟨Nat.le_add_left _ _, Nat.add_le_add_right (Finset.le_sup (f := id) hn) m⟩,
    interior_subset hg⟩

/-- **Uniform recurrence of powers in a compact group.** In a compact topological group, for
every neighbourhood `U` of `1` there is a bound `N` such that every element `g` has a power
`g ^ n` in `U` with `1 ≤ n ≤ N`. -/
@[to_additive /-- **Uniform recurrence of multiples in a compact additive group.** In a compact
topological additive group, for every neighbourhood `U` of `0` there is a bound `N` such that
every element `g` has a multiple `n • g` in `U` with `1 ≤ n ≤ N`. -/]
theorem exists_forall_exists_pow_mem_of_mem_nhds_one {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : ℕ, ∀ g : G, ∃ n ∈ Finset.Icc 1 N, g ^ n ∈ U :=
  exists_forall_exists_pow_mem_Icc_of_mem_nhds_one hU 1

end TauCeti

end
