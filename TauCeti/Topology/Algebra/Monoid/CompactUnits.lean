/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Algebra.Group.Units.Basic

/-!
# Units of compact topological monoids

In a compact topological monoid the units need not form an open set: in the product of countably
many copies of `ℤ_p` they do not. When they do and the monoid is an R₀ space, as for the integers
of a finite product of nonarchimedean local fields, they also form a closed set, so that being a
unit is a locally constant condition. Without the R₀ axiom this fails for `{0, 1}` under
multiplication, with `{1}` open and `{0}` not.

In a compact T₁ topological monoid the units always form a closed set. In particular, if they are
dense then the monoid is a group.

## Main results

* `TauCeti.isClosed_setOf_isUnit_of_closure_one_subset`: in a compact topological monoid, the units
  form a closed set if the closure of `{1}` consists of units.
* `IsOpen.isClosed_setOf_isUnit`: in a compact topological monoid that is an R₀ space, the units
  form a closed set if they form an open set.
* `TauCeti.isClosed_setOf_isUnit`: in a compact T₁ topological monoid, the units form a closed set.
* `Dense.isUnit`: a compact T₁ topological monoid with a dense set of units is a group.
-/

public section

/-- In a compact topological monoid, the units form a closed set if the closure of `{1}` consists of
units. -/
@[to_additive /-- In a compact topological additive monoid, the additive units form a closed set if
the closure of `{0}` consists of additive units. -/]
theorem TauCeti.isClosed_setOf_isUnit_of_closure_one_subset {M : Type*} [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] [CompactSpace M]
    (h : closure {(1 : M)} ⊆ {u : M | IsUnit u}) : IsClosed {u : M | IsUnit u} := by
  -- An element `u` is a unit if and only if `u * v` and `v * u` lie in the closure of `{1}` for
  -- some `v`, and projections along compact spaces are closed.
  have hU : {u : M | IsUnit u} = Prod.fst '' {p : M × M |
      p.1 * p.2 ∈ closure {1} ∧ p.2 * p.1 ∈ closure {1}} := by
    ext u
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u.val, u⁻¹.val), by simpa using subset_closure (Set.mem_singleton 1), rfl⟩
    · rintro ⟨p, ⟨huv, hvu⟩, rfl⟩
      exact TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul (h hvu) (h huv)
  rw [hU]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_closure.preimage continuous_mul).inter
    (isClosed_closure.preimage (continuous_snd.mul continuous_fst)))

/-- In a compact topological monoid that is an R₀ space, such as a compact topological ring, the
units form a closed set if they form an open set. -/
theorem IsOpen.isClosed_setOf_isUnit {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [CompactSpace M] [R0Space M] (hU : IsOpen {u : M | IsUnit u}) :
    IsClosed {u : M | IsUnit u} := by
  refine TauCeti.isClosed_setOf_isUnit_of_closure_one_subset ?_
  rw [R0Space.closure_singleton]
  exact fun x hx ↦ Filter.mem_ker.mp hx _ (hU.mem_nhds isUnit_one)

/-- In a compact T₁ topological monoid, the units form a closed set. -/
@[to_additive /-- In a compact T₁ topological additive monoid, the additive units form a closed
set. -/]
theorem TauCeti.isClosed_setOf_isUnit {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [CompactSpace M] [T1Space M] : IsClosed {u : M | IsUnit u} :=
  isClosed_setOf_isUnit_of_closure_one_subset <| by simp

/-- If the units of a compact T₁ topological monoid are dense, then every element is a unit. -/
@[to_additive /-- If the additive units of a compact T₁ topological additive monoid are dense, then
every element is an additive unit. -/]
theorem Dense.isUnit {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M] [CompactSpace M]
    [T1Space M] (h : Dense {u : M | IsUnit u}) (m : M) : IsUnit m :=
  TauCeti.isClosed_setOf_isUnit.closure_subset (h m)
