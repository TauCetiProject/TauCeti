/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Compactness.Compact

/-!
# Compact support of products of functions of the coordinates

A product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions of the coordinates of a finite product
space is compactly supported, since it vanishes off the compact set `∏ᵢ tsupport gᵢ`.

## Main results

* `HasCompactSupport.fintype_prod`: a product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions
  of the coordinates is compactly supported on the product space.
-/

public section

/-- A product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions of the coordinates is compactly
supported on the product space: it vanishes off the compact set `∏ᵢ tsupport gᵢ`. -/
theorem HasCompactSupport.fintype_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {M : Type*} [CommMonoidWithZero M] {g : ∀ i, X i → M}
    (hg : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport fun x : ∀ i, X i ↦ ∏ i, g i (x i) := by
  refine .intro' (isCompact_univ_pi hg) (isClosed_set_pi fun i _ ↦ isClosed_tsupport (g i))
    fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hx (Set.mem_univ_pi.2 h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)
