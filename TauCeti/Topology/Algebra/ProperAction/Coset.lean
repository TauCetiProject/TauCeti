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
translation is proper (`QuotientGroup.properSMul_of_isCompact`): the map `(g, h) ↦ (g h, h)` is a
homeomorphism of `G × G`, and the projection `G → G ⧸ K` is proper. The stabilizer of the coset
`g K` is `g K g⁻¹` (`QuotientGroup.stabilizer_mk`), for any subgroup `K`.
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {K : Subgroup G}

variable (K) in
/-- The stabilizer of the coset `g K` is the conjugate subgroup `g K g⁻¹`. -/
theorem stabilizer_mk (g : G) :
    MulAction.stabilizer G (g : G ⧸ K) = K.map (MulAut.conj g).toMonoidHom := by
  have hg : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by simp
  rw [hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]

/-- **A topological group acts properly on the cosets of a compact subgroup.** -/
theorem properSMul_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) : ProperSMul G (G ⧸ K) where
  isProperMap_smul_pair := by
    have hπ := isProperMap_mk_of_isCompact hK
    -- On `G × G` the map lifts to `(g, h) ↦ (g h, h)`, the proper map of the action of `G` on `G`.
    refine isProperMap_of_comp_of_surj (f := Prod.map id ((↑) : G → G ⧸ K))
      (continuous_id.prodMap continuous_mk) (by fun_prop) ?_
      (Function.surjective_id.prodMap mk_surjective)
    exact (hπ.prodMap hπ).comp (ProperSMul.isProperMap_smul_pair (G := G) (X := G))

end QuotientGroup
