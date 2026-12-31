/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Levels of proper maps to a dual module

A map `μ : X → V*` to the dual of a module with a basis `b` is read in coordinates as
`x ↦ (j ↦ μ x (b j))`. Properness of this coordinate map makes sense without a topology on `V*`,
and it makes the levels of `μ` compact, because they are the fibers of the coordinate map
(`Module.Basis.preimage_singleton_eq_preimage_apply`). An example is a proper moment map, with
values in the dual of a Lie algebra.

## Main results

* `Module.Basis.compactSpace_of_isInducing_of_range_eq`: a level of a map to a dual that is proper
  when read in a basis is compact.
-/

public section

open Set

/-- **A level of a proper map to a dual is compact.** Let `μ : X → V*` be proper when read in a
basis of `V`, and let an inducing map `i : Z → X` present the level `μ⁻¹(c)`. Then `Z` is
compact. -/
theorem Module.Basis.compactSpace_of_isInducing_of_range_eq {κ R V X Z : Type*} [CommSemiring R]
    [TopologicalSpace R] [AddCommMonoid V] [Module R V] [TopologicalSpace X] [TopologicalSpace Z]
    (b : Module.Basis κ R V) {μ : X → Module.Dual R V} (hμ : IsProperMap fun x j ↦ μ x (b j))
    {i : Z → X} (hi : Topology.IsInducing i) {c : Module.Dual R V} (hiμ : range i = μ ⁻¹' {c}) :
    CompactSpace Z :=
  hμ.compactSpace_of_isInducing_of_range_eq hi
    (hiμ.trans (b.preimage_singleton_eq_preimage_apply μ c))
