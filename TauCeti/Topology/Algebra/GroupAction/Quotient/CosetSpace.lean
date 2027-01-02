/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit spaces of coset spaces

Let a group `M` act on a group `G` with a topology and, compatibly, on the coset space `G ⧸ K` of a
subgroup `K`. When `M` is a subgroup of `G` acting by left multiplication, the orbit space
`M \ (G ⧸ K)` is the space of double cosets `M \ G / K`. For trivial `K` the orbit space
`M \ (G ⧸ K)` is `M \ G`: this file gives the homeomorphism. No continuity of the actions or of the
multiplication of `G` is needed.

## Main definitions

* `TauCeti.MulAction.orbitRelQuotientQuotientBotHomeomorph`: the homeomorphism
  `M \ G ≃ₜ M \ (G ⧸ ⊥)`, `[g] ↦ [g ⊥]`.
-/

public section

open MulAction Topology

namespace TauCeti

variable {M G : Type*} [Group M] [Group G] [TopologicalSpace G] [MulAction M G]
  [MulAction M (G ⧸ (⊥ : Subgroup G))]

/-- If actions of `M` on a group `G` and on `G ⧸ ⊥` are compatible, dividing `G` by the trivial
subgroup does not change the orbit space: `M \ G` is homeomorphic to `M \ (G ⧸ ⊥)`. The
compatibility is a hypothesis, and not derived from `MulAction.QuotientAction`, so that the
statement also applies to the restriction of such actions to a subgroup of `M`. -/
noncomputable def MulAction.orbitRelQuotientQuotientBotHomeomorph
    (h : ∀ (m : M) (g : G), m • (g : G ⧸ (⊥ : Subgroup G)) = ((m • g : G) : G ⧸ (⊥ : Subgroup G))) :
    orbitRel.Quotient M G ≃ₜ orbitRel.Quotient M (G ⧸ (⊥ : Subgroup G)) :=
  have hq : IsQuotientMap (Quotient.mk (orbitRel M (G ⧸ (⊥ : Subgroup G)))) :=
    isQuotientMap_quotient_mk'
  (hq.comp (QuotientGroup.isQuotientMap_mk ⊥)).orbitRelQuotientHomeomorph fun g g' ↦ by
    rw [Function.comp_apply, Function.comp_apply, Quotient.eq, orbitRel_apply, mem_orbit_iff,
      mem_orbit_iff]
    refine exists_congr fun m ↦ ?_
    rw [h, QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

/-- The homeomorphism `M \ G ≃ₜ M \ (G ⧸ ⊥)` sends the orbit of `g` to the orbit of its coset. -/
@[simp]
theorem MulAction.orbitRelQuotientQuotientBotHomeomorph_mk
    (h : ∀ (m : M) (g : G), m • (g : G ⧸ (⊥ : Subgroup G)) = ((m • g : G) : G ⧸ (⊥ : Subgroup G)))
    (g : G) :
    MulAction.orbitRelQuotientQuotientBotHomeomorph h (Quotient.mk _ g) =
      Quotient.mk _ (g : G ⧸ (⊥ : Subgroup G)) := by
  rw [MulAction.orbitRelQuotientQuotientBotHomeomorph,
    IsQuotientMap.orbitRelQuotientHomeomorph_mk, Function.comp_apply]

/-- The inverse of `M \ G ≃ₜ M \ (G ⧸ ⊥)` sends the orbit of the coset of `g` to the orbit of
`g`. -/
@[simp]
theorem MulAction.orbitRelQuotientQuotientBotHomeomorph_symm_mk
    (h : ∀ (m : M) (g : G), m • (g : G ⧸ (⊥ : Subgroup G)) = ((m • g : G) : G ⧸ (⊥ : Subgroup G)))
    (g : G) :
    (MulAction.orbitRelQuotientQuotientBotHomeomorph h).symm
        (Quotient.mk _ (g : G ⧸ (⊥ : Subgroup G))) = Quotient.mk _ g := by
  rw [Homeomorph.symm_apply_eq, MulAction.orbitRelQuotientQuotientBotHomeomorph_mk]

end TauCeti
