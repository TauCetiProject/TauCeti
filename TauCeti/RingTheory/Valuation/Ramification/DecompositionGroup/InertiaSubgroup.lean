/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# The inertia group of a valuation subring and Mathlib's inertia subgroup

Let `L/K` be an extension of fields and `A` a valuation subring of `L`. Mathlib's inertia subgroup
of `A` (`ValuationSubring.inertiaSubgroup K A`) is a subgroup of the decomposition subgroup, the
kernel of its action on the residue field. Tau Ceti's inertia group of `A` for the action of
`Gal(L/K)` on `L` (`ValuationSubring.inertiaGroup`) is the subgroup of `Gal(L/K)` of the Frobenius
elements for `q = 1`. The two are the same subgroup of `Gal(L/K)`, so results proved for either
apply to the other.

## Main results

* `ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup`: the inertia group of `A` in
  `Gal(L/K)` is the image of Mathlib's inertia subgroup.
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

/-- **The two inertia groups of a valuation subring agree.** The inertia group of `A` for the
action of `Gal(L/K)` on `L`, made of the elements of the decomposition group acting trivially on
the residue field, is the image in `Gal(L/K)` of Mathlib's inertia subgroup of `A`. -/
theorem inertiaGroup_algEquiv_eq_map_inertiaSubgroup :
    A.inertiaGroup (L ≃ₐ[K] L) = (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype := by
  ext σ
  rw [mem_inertiaGroup_iff, isFrob_iff, mem_map_inertiaSubgroup_iff]
  -- both decomposition groups are the stabilizer of `A`
  refine and_congr ?_ (forall₂_congr fun x _ ↦ ?_)
  · rw [mem_decompositionGroup_iff, MulAction.mem_stabilizer_iff]
  · rw [pow_one, AlgEquiv.smul_def]

end ValuationSubring
