/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.CyclicallyTrivial
import TauCeti.Algebra.Group.Exponent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent

/-!
# Restriction to a subgroup and cyclically trivial first cohomology

If the cyclically trivial first cohomology of a subgroup `S` of `G` vanishes, then that of `G`
vanishes, provided that the index of `S` acts bijectively on the module. A cocycle that is a
coboundary on `S` is then a coboundary on `G`. No openness of `S` is needed.

## Main results

* `Subgroup.H1Cyc_eq_bot_of_bijective_index`: if multiplication by the index of the subgroup is
  bijective on `M`, the vanishing for the subgroup implies the vanishing for `G`.
* `Subgroup.H1Cyc_eq_bot_of_coprime_index`: the case of an index prime to an exponent of `M`.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Let `S` be a subgroup of `G` such that multiplication by the index of `S` is bijective on `M`.
If the cyclically trivial first cohomology of `S` vanishes, then that of `G` vanishes. -/
theorem _root_.Subgroup.H1Cyc_eq_bot_of_bijective_index (S : Subgroup G)
    (hS : Function.Bijective fun m : M ↦ S.index • m) (h : H1Cyc S M = ⊥) : H1Cyc G M = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦
    S.explicitRes1_injective_of_bijective_index hS ?_
  rw [map_zero]
  exact (AddSubgroup.eq_bot_iff_forall _).1 h _ (S.explicitRes1_mem_H1Cyc hx)

/-- If an integer `e` kills `M` and `S` is a subgroup of index prime to `e`, the cyclically trivial
first cohomology of `G` vanishes as soon as that of `S` vanishes. -/
theorem _root_.Subgroup.H1Cyc_eq_bot_of_coprime_index (S : Subgroup G) {e : ℕ}
    (he : ∀ y : M, e • y = 0)
    (hcop : S.index.Coprime e) (h : H1Cyc S M = ⊥) : H1Cyc G M = ⊥ :=
  S.H1Cyc_eq_bot_of_bijective_index (nsmul_right_bijective_of_coprime he hcop) h

end TauCeti.ContCohomology
