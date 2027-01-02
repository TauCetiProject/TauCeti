/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Covering.Quotient

/-!
# The quotient covering of a discrete submodule

For a discrete submodule `L` of a topological module `M`, for instance a lattice in a real or
complex vector space, the projection `M → M / L` is a quotient covering for the translations by `L`
(`Submodule.isQuotientCoveringMap_orbitRelQuotient_mk`). It is the multiplicative form of
`AddSubgroup.isAddQuotientCoveringMap_quotientMk`, for the results on quotient coverings that are
stated for a multiplicative group, such as those on automorphy factors and their bundles.
-/

public section

/-- The projection `M → M / L` by a discrete submodule `L` is a quotient covering for the
translations by `L`, written multiplicatively. -/
theorem Submodule.isQuotientCoveringMap_orbitRelQuotient_mk {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (L : Submodule R M) [DiscreteTopology L] :
    IsQuotientCoveringMap (_root_.Quotient.mk (AddAction.orbitRel L M)) (Multiplicative L) :=
  -- The elements of `L`, their topology and their translations of `M`, and so the orbit relation,
  -- are by definition those of `L.toAddSubgroup`, for which the result is known.
  L.toAddSubgroup.isAddQuotientCoveringMap_quotientMk.toMultiplicative _
