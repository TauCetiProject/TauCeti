/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Iterates of the action of a normalizer

The inclusion of the subgroup intertwines conjugation on the subgroup
with conjugation in the ambient group. We use this to transfer contraction.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Under the inclusion of a subgroup, iterates of conjugation by a normalizer element
agree with the iterates in the ambient group. -/
@[simp] theorem coe_iterate_normalizerConj_apply {H : Subgroup G}
    (s : Subgroup.normalizer (H : Set G))
    (n : ℕ) (v : H) : ((H.normalizerConj s)^[n] v : G) =
      (TauCeti.ContinuousAut.conj (s : G))^[n] v := by
  have h : Function.Semiconj (Subtype.val : H → G) (H.normalizerConj s)
      (TauCeti.ContinuousAut.conj (s : G)) := fun x ↦ by
    rw [Subgroup.coe_normalizerConj_apply, TauCeti.ContinuousAut.conj_apply, Subgroup.coe_inv]
  exact h.iterate_right n v

end Subgroup
