/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# The action of a topological group on the cosets of a compact subgroup

Let `K` be a compact subgroup of a topological group `G`. The action of `G` on `G ⧸ K` by left
translation is proper (`QuotientGroup.properSMul_of_isCompact`): it is transitive, and the orbit map
of the coset `K` is the projection `G → G ⧸ K`, which is proper. The stabilizer of the coset `g K`
is `g K g⁻¹` (`TauCeti.stabilizer_quotientGroup_mk K g`), for any subgroup `K`.
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {K : Subgroup G}

/-- **A topological group acts properly on the cosets of a compact subgroup.** -/
theorem properSMul_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) : ProperSMul G (G ⧸ K) :=
  MulAction.properSMul_of_proper_orbitMap (x := ((1 : G) : G ⧸ K)) <| by
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] using
      isProperMap_mk_of_isCompact hK

end QuotientGroup
