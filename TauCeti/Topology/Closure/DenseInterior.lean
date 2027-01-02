/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.NhdsWithin

/-!
# Sets with dense interior

A set `s` has dense interior when `s ⊆ closure (interior s)`. Calculus within a set asks for this
condition: derivatives at boundary points are then limits of derivatives at interior points. This
file shows that the condition passes to subsets that are open in the set, to products of two sets,
and to products of families over a finite index set.

## Main results

* `TauCeti.inter_subset_closure_interior`: if `s` has dense interior and `u` is open, then `s ∩ u`
  has dense interior.
* `TauCeti.prod_subset_closure_interior`: a product `s ×ˢ t` of sets with dense interior has dense
  interior.
* `TauCeti.pi_subset_closure_interior`: a product `I.pi s` over a finite set `I` of indices of sets
  with dense interior has dense interior.
-/

public section

open Set

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The intersection of a set with dense interior and an open set has dense interior. -/
theorem inter_subset_closure_interior {s u : Set X} (hs : s ⊆ closure (interior s))
    (hu : IsOpen u) : s ∩ u ⊆ closure (interior (s ∩ u)) := by
  rw [interior_inter, hu.interior_eq]
  exact (inter_subset_inter_left u hs).trans hu.closure_inter

/-- The product of two sets with dense interior has dense interior. -/
theorem prod_subset_closure_interior {s : Set X} {t : Set Y} (hs : s ⊆ closure (interior s))
    (ht : t ⊆ closure (interior t)) : s ×ˢ t ⊆ closure (interior (s ×ˢ t)) := by
  rw [interior_prod_eq, closure_prod_eq]
  exact prod_mono hs ht

/-- The product over a finite set of indices of sets with dense interior has dense interior. -/
theorem pi_subset_closure_interior {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {I : Set ι} (hI : I.Finite) {s : ∀ i, Set (Z i)}
    (hs : ∀ i ∈ I, s i ⊆ closure (interior (s i))) : I.pi s ⊆ closure (interior (I.pi s)) := by
  rw [interior_pi_set hI, closure_pi_set]
  exact pi_mono hs

end TauCeti
