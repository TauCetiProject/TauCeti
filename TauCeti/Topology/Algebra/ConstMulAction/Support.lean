/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Topology.Algebra.GroupAction.Cutoff

/-!
# Translates of compactly supported functions under properly discontinuous actions

Let a group `G` act properly discontinuously on a weakly locally compact space `T`. For a function
`h` on `T` with compact support, the translates `x ↦ h (g • x)`, `g ∈ G`, have locally finite
supports (`TauCeti.MulAction.locallyFinite_support_apply_smul`), since only finitely many
translates of a compact set meet the compact set `tsupport h`. Near each point only finitely many
translates are nonzero, so the orbit sum `x ↦ ∑' g, h (g • x)` is locally a finite sum; this is
how a compactly supported function on `T` is periodized to a `G`-invariant one.

For the same reason a compact set contains boundedly many points of each orbit, counted with
multiplicity (`MulAction.exists_forall_encard_smul_mem_le`).

## Main results

* `MulAction.exists_forall_encard_smul_mem_le`: at most `N` elements of `G` carry a given point
  into a compact set, with `N` independent of the point.
* `TauCeti.exists_finset_eventually_tsum_eq_sum_comp_smul`: near each point, the orbit sum of a
  compactly supported function is a finite sum over a fixed finite set of group elements.
-/

public section

open Set in
/-- Under a properly discontinuous action, at most `N` group elements carry a given point into a
compact set `K`, where `N` does not depend on the point. -/
@[to_additive
/-- Under a properly discontinuous additive action, at most `N` group elements carry a given point
into a compact set `K`, where `N` does not depend on the point. -/]
theorem MulAction.exists_forall_encard_smul_mem_le {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ProperlyDiscontinuousSMul G X] {K : Set X} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : X, {g : G | g • x ∈ K}.encard ≤ N := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK hK
  refine ⟨hfin.toFinset.card, fun x ↦ ?_⟩
  rw [← encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
  rcases {g : G | g • x ∈ K}.eq_empty_or_nonempty with h | ⟨g₀, hg₀⟩
  · simp [h]
  -- `g ↦ g * g₀⁻¹` maps the set injectively into the elements moving `K` to meet itself.
  · refine encard_le_encard_of_injOn (f := fun g ↦ g * g₀⁻¹) (fun g hg ↦ ?_)
      (mul_left_injective _).injOn
    exact ⟨g • x, ⟨g₀ • x, hg₀, by simp [mul_smul]⟩, hg⟩

namespace TauCeti

open Filter Topology
open scoped Pointwise

variable {G T M : Type*} [TopologicalSpace T] [Group G] [MulAction G T]
  [ProperlyDiscontinuousSMul G T] [WeaklyLocallyCompactSpace T]

/-- Under a properly discontinuous action of a group on a weakly locally compact space, the orbit
sum `x ↦ ∑' g, h (g • x)` of a compactly supported function `h` agrees near each point with a
finite sum over a fixed finite set of group elements, outside of which every translate vanishes
near that point. -/
theorem exists_finset_eventually_tsum_eq_sum_comp_smul [AddCommMonoid M] [TopologicalSpace M]
    {h : T → M} (hh : HasCompactSupport h) (x₀ : T) :
    ∃ s : Finset G, ∀ᶠ x in 𝓝 x₀, (∀ g ∉ s, h (g • x) = 0) ∧
      ∑' g : G, h (g • x) = ∑ g ∈ s, h (g • x) := by
  obtain ⟨s, hs⟩ := (MulAction.locallyFinite_support_apply_smul (G := G)
    fun _ hK ↦ finite_disjoint_inter_image hK hh.isCompact).exists_finset_support x₀
  refine ⟨s, hs.mono fun x hx ↦ ⟨fun g hg ↦ ?_, tsum_eq_sum fun g hg ↦ ?_⟩⟩ <;>
    exact Function.notMem_support.mp fun h' ↦ hg (hx h')

end TauCeti
