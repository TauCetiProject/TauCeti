/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.RestrictedProduct.Principal
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# The open subgroup of integral points of a restricted product

For open subgroups `U i` of topological groups `G i`, the points of `Πʳ i, [G i, U i]` all of whose
coordinates are integral form an open subgroup `∏ i, U i`. It is the reference level at which test
functions and Haar measures on the restricted product are normalized.

## Main definitions

* `TauCeti.integralOpenSubgroup U`: the subgroup `∏ i, U i`, as an open subgroup of
  `Πʳ i, [G i, U i]`.
* `OpenSubgroup.fact_forall_isOpen`: a family of open subgroups satisfies the openness condition
  under which `Πʳ i, [G i, U i]` is a topological group.

## Main results

* `TauCeti.isCompact_integralOpenSubgroup`: it is compact when every `U i` is.
-/

public section

open RestrictedProduct
open scoped RestrictedProduct

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- A family of open subgroups satisfies the openness condition which makes `Πʳ i, [G i, U i]` a
topological group. -/
instance OpenSubgroup.fact_forall_isOpen (U : ∀ i, OpenSubgroup (G i)) :
    Fact (∀ i, IsOpen (U i : Set (G i))) :=
  ⟨fun i ↦ (U i).isOpen⟩

namespace TauCeti

/-- The open subgroup `∏ i, U i` of the restricted product `Πʳ i, [G i, U i]`, consisting of the
points all of whose coordinates are integral. -/
noncomputable def integralOpenSubgroup (U : ∀ i, OpenSubgroup (G i)) :
    OpenSubgroup (Πʳ i, [G i, U i]) :=
  levelOpenSubgroup U ∅ fun i _ ↦ (U i).isOpen

variable {U : ∀ i, OpenSubgroup (G i)}

@[simp]
theorem mem_integralOpenSubgroup {x : Πʳ i, [G i, U i]} :
    x ∈ integralOpenSubgroup U ↔ ∀ i, x i ∈ U i := by
  simp [integralOpenSubgroup]

/-- As a subset, `integralOpenSubgroup U` is the coordinate box of `U`. -/
theorem coe_integralOpenSubgroup_eq_box (U : ∀ i, OpenSubgroup (G i)) :
    (integralOpenSubgroup U : Set (Πʳ i, [G i, U i])) = box fun i ↦ (U i : Set (G i)) := by
  ext x
  rw [mem_box]
  exact mem_integralOpenSubgroup

/-- The open subgroup `∏ i, U i` is compact when every `U i` is. -/
theorem isCompact_integralOpenSubgroup (hU : ∀ i, IsCompact (U i : Set (G i))) :
    IsCompact (integralOpenSubgroup U : Set (Πʳ i, [G i, U i])) := by
  rw [coe_integralOpenSubgroup_eq_box]
  exact isCompact_box hU (.of_forall fun _ ↦ subset_rfl)

end TauCeti
