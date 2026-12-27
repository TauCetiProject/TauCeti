/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Relations which hold near every point on its right

In a second countable linear order, a property of pairs of points which holds for all pairs close
enough to `p` on its right, for every `p`, holds between `t` and all points close enough to `t`, on
both sides, for all `t` outside a countable set
(`TauCeti.countable_not_eventually_nhds_of_eventually_nhdsGT_prod`).

Applied to the relations `dist (f s) (f t) < ε`, this is the classical fact that a function with a
limit from the right at every point is continuous outside a countable set. The statement for
relations also applies when closeness is not given by a distance, as for convergence in measure.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- Let `r` be a relation on a second countable linear order such that, for every `p`, `r s t` holds
for all `s` and `t` close enough to `p` on its right. Then, for all `t` outside a countable set,
`r s t` holds for all `s` close enough to `t`, on both sides. -/
theorem countable_not_eventually_nhds_of_eventually_nhdsGT_prod {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] {r : α → α → Prop}
    (h : ∀ p, ∀ᶠ q in 𝓝[>] p ×ˢ 𝓝[>] p, r q.1 q.2) :
    {t | ¬∀ᶠ s in 𝓝 t, r s t}.Countable := by
  -- every point of this set is isolated on the right in it
  refine Countable.mono (fun p hp ↦ ?_)
    (countable_setOfPred_isolated_right_within (s := {t | ¬∀ᶠ s in 𝓝 t, r s t}))
  refine ⟨hp, ?_⟩
  by_contra hne
  obtain ⟨U, hU, hUr⟩ := eventually_prod_self_iff.1 (h p)
  obtain ⟨V, hV, hpV, hVU⟩ := mem_nhdsWithin.1 hU
  -- otherwise, some other point `t` of the set is so close to `p` that `r` holds near `t`
  obtain ⟨t, ⟨ht, hpt⟩, htV⟩ :=
    (neBot_iff.2 hne).nonempty_of_mem (inter_mem_nhdsWithin _ (hV.mem_nhds hpV))
  refine ht ?_
  filter_upwards [(hV.inter isOpen_Ioi).mem_nhds ⟨htV, hpt⟩] with s hs
  exact hUr s (hVU hs) t (hVU ⟨htV, hpt⟩)

end TauCeti
