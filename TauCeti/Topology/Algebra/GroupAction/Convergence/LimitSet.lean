/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Collapsing
import Mathlib.Algebra.Group.Action.Pointwise.Set.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect

/-!
# Limit sets of convergence groups

The *limit set* of a group acting on a topological space is the set of accumulation points of its
orbits. For a group with the convergence property on a compact Hausdorff space with at least three
points it is the closure of the set of points to which infinite sets of group elements collapse.
In particular it is closed. This fails for general actions by homeomorphisms.

## Main declarations

* `TauCeti.limitSet`: the limit set of an action.
* `TauCeti.smul_mem_limitSet_iff`: the limit set is invariant.
* `TauCeti.HasConvergenceProperty.limitSet_eq_closure`: the limit set is the closure of the set of
  attracting points of infinite collapsing sets.
* `TauCeti.HasConvergenceProperty.isClosed_limitSet`: the limit set is closed.
* `TauCeti.IsCollapsing.limitSet_eq_singleton`: if a whole infinite group is collapsing for
  `(p, p)`, its limit set is `{p}`.

## References

* B. H. Bowditch, *Convergence groups and configuration spaces*, in Geometric Group Theory Down
  Under (1999), §2.
-/

public section

open Filter Function MulAction Set Topology
open scoped Pointwise

namespace TauCeti

variable {G Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y] {Φ : Set G} {a b x : Y}

/-- The limit set of an action: the points that are accumulation points of some orbit. -/
def limitSet (G Y : Type*) [Group G] [MulAction G Y] [TopologicalSpace Y] : Set Y :=
  {x | ∃ y : Y, AccPt x (𝓟 (orbit G y))}

/-- A point is in the limit set exactly when it is an accumulation point of some orbit. -/
theorem mem_limitSet_iff : x ∈ limitSet G Y ↔ ∃ y : Y, AccPt x (𝓟 (orbit G y)) :=
  Iff.rfl

/-- The limit set of an action by homeomorphisms is invariant. -/
@[simp]
theorem smul_mem_limitSet_iff [ContinuousConstSMul G Y] (g : G) :
    g • x ∈ limitSet G Y ↔ x ∈ limitSet G Y := by
  have key (g : G) {x : Y} (hx : x ∈ limitSet G Y) : g • x ∈ limitSet G Y := by
    obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hx
    refine mem_limitSet_iff.2 ⟨y, ?_⟩
    have := hy.map (continuous_const_smul g).continuousAt (MulAction.injective g)
    rwa [map_principal, image_smul, smul_orbit] at this
  exact ⟨fun h ↦ inv_smul_smul g x ▸ key g⁻¹ h, key g⟩

/-- A finite group acting on a T1 space has empty limit set. -/
@[simp]
theorem limitSet_eq_empty_of_finite [Finite G] [T1Space Y] : limitSet G Y = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hx
  exact Set.Infinite.of_accPt hy (Set.finite_range fun g : G ↦ g • y)

/-- On a compact space with at least three points, every limit of attracting points of infinite
collapsing sets is in the limit set. -/
private theorem mem_limitSet_of_mem_closure [CompactSpace Y] (hY : 3 ≤ ENat.card Y)
    (hx : x ∈ closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b}) :
    x ∈ limitSet G Y := by
  obtain ⟨p, hp⟩ := (nonempty_distinctTriples_iff (G := G)).2 hY
  replace hp : Injective p := mem_distinctTriples_iff.1 hp
  -- It suffices that the three orbits together accumulate at `x`.
  suffices h : AccPt x (𝓟 (orbit G (p 0)) ⊔ 𝓟 (orbit G (p 1)) ⊔ 𝓟 (orbit G (p 2))) by
    rw [accPt_sup, accPt_sup] at h
    rcases h with (h | h) | h
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  rw [sup_principal, sup_principal, accPt_iff_nhds]
  intro U hU
  obtain ⟨b, hbU, Φ, hΦ, a, h⟩ := mem_closure_iff_nhds.1 hx _ (interior_mem_nhds.2 hU)
  have horb (g : G) (i : Fin 3) :
      g • p i ∈ orbit G (p 0) ∪ orbit G (p 1) ∪ orbit G (p 2) := by
    fin_cases i <;> simp
  -- Two of the three points differ from the repelling point.
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ p i ≠ a ∧ p j ≠ a := by
    by_cases h0 : p 0 = a
    · exact ⟨1, 2, by decide, h0 ▸ hp.ne (by decide), h0 ▸ hp.ne (by decide)⟩
    · by_cases h1 : p 1 = a
      · exact ⟨0, 2, by decide, h0, h1 ▸ hp.ne (by decide)⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
  have := hΦ.cofinite_inf_principal_neBot
  have hbU : U ∈ 𝓝 b := mem_interior_iff_mem_nhds.1 hbU
  obtain ⟨g, hgi, hgj⟩ :=
    ((h.tendsto_smul hi).eventually hbU |>.and ((h.tendsto_smul hj).eventually hbU)).exists
  by_cases hgx : g • p i = x
  · exact ⟨g • p j, ⟨hgj, horb g j⟩,
      fun hgx' ↦ hij (hp (MulAction.injective g (hgx.trans hgx'.symm)))⟩
  · exact ⟨g • p i, ⟨hgi, horb g i⟩, hgx⟩

/-- Under the convergence property, a point of the limit set is a limit of attracting points of
infinite collapsing sets. -/
private theorem HasConvergenceProperty.limitSet_subset_closure [CompactSpace Y] [T2Space Y]
    [ContinuousConstSMul G Y] (h : HasConvergenceProperty G Y) :
    limitSet G Y ⊆ closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b} := by
  rintro x ⟨y, hy⟩
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  -- Infinitely many elements of the group move `y` into `V`; some of them collapse.
  have hinf : {g : G | g • y ∈ V}.Infinite := by
    refine fun hfin ↦ (hfin.image (· • y)).not_infinite ?_
    refine (Set.Infinite.of_accPt (hy.nhds_inter hV)).mono ?_
    rintro _ ⟨hgV, g, rfl⟩
    exact ⟨g, hgV, rfl⟩
  obtain ⟨Φ, hΦ, hΦinf, a, b, hab⟩ := hasConvergenceProperty_def.1 h _ hinf
  by_cases hya : y = a
  · obtain ⟨g, hg⟩ := hΦinf.nonempty
    subst hya
    exact ⟨g • y, hVU (hΦ hg), g • Φ⁻¹, infinite_smul_set.2 (infinite_inv.2 hΦinf), b,
      hab.inv.smul g⟩
  · have := hΦinf.cofinite_inf_principal_neBot
    refine ⟨b, hVU (hVc.mem_of_tendsto (hab.tendsto_smul hya) ?_), Φ, hΦinf, a, hab⟩
    exact eventually_inf_principal.2 (.of_forall hΦ)

/-- For an action by homeomorphisms with the convergence property on a compact Hausdorff space with
at least three points, the limit set is the closure of the set of attracting points of infinite
collapsing sets. -/
theorem HasConvergenceProperty.limitSet_eq_closure [CompactSpace Y] [T2Space Y]
    [ContinuousConstSMul G Y] (h : HasConvergenceProperty G Y) (hY : 3 ≤ ENat.card Y) :
    limitSet G Y = closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b} :=
  h.limitSet_subset_closure.antisymm fun _ ↦ mem_limitSet_of_mem_closure hY

/-- The limit set of an action by homeomorphisms with the convergence property on a compact
Hausdorff space is closed. -/
theorem HasConvergenceProperty.isClosed_limitSet [CompactSpace Y] [T2Space Y]
    [ContinuousConstSMul G Y] (h : HasConvergenceProperty G Y) : IsClosed (limitSet G Y) := by
  rcases lt_or_ge (ENat.card Y) 3 with hY | hY
  · have : Finite Y := ENat.card_lt_top.1 (hY.trans (ENat.natCast_lt_top 3))
    exact (toFinite _).isClosed
  · exact h.limitSet_eq_closure hY ▸ isClosed_closure

/-- If an infinite group acting on a compact Hausdorff space with a second point is collapsing for
`(p, p)`, its limit set is `{p}`. -/
theorem IsCollapsing.limitSet_eq_singleton [Infinite G] [Nontrivial Y] [CompactSpace Y] [T2Space Y]
    {p : Y} (h : IsCollapsing (univ : Set G) p p) : limitSet G Y = {p} := by
  -- Only finitely many elements of the group move a given point into a compact set missing `p`.
  have hfin {V : Set Y} (hV : IsCompact V) (hpV : p ∉ V) (y : Y) : {g : G | g • y ∈ V}.Finite := by
    rcases eq_empty_or_nonempty {g : G | g • y ∈ V} with he | ⟨g₁, hg₁⟩
    · exact he ▸ finite_empty
    · refine ((isCollapsing_def.1 h V V hV hV hpV hpV).preimage
        (mul_left_injective g₁⁻¹).injOn).subset fun g hg ↦ ?_
      exact ⟨mem_univ _, g • y, ⟨g₁ • y, hg₁, by simp [mul_smul]⟩, hg⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
  · rintro x ⟨y, hy⟩
    by_contra hxp
    obtain ⟨V, hV, hVp, hVc⟩ := local_compact_nhds (isOpen_ne.mem_nhds hxp)
    refine Set.Infinite.of_accPt (hy.nhds_inter hV) ?_
    refine ((hfin hVc (fun hp ↦ hVp hp rfl) y).image (· • y)).subset ?_
    rintro _ ⟨hgV, g, rfl⟩
    exact ⟨g, hgV, rfl⟩
  · obtain ⟨y, hy⟩ := exists_ne p
    have ht : Tendsto (fun g : G ↦ g • y) cofinite (𝓝 p) := by simpa using h.tendsto_smul hy
    refine mem_limitSet_iff.2 ⟨y, accPt_iff_nhds.2 fun U hU ↦ ?_⟩
    -- The elements moving `y` to `p` are the inverses of those moving `p` to `y`.
    have hne : {g : G | g • y = p}.Finite :=
      (hfin isCompact_singleton (notMem_singleton_iff.2 hy.symm) p).inv.subset fun g hg ↦
        inv_smul_eq_iff.2 (Eq.symm hg)
    obtain ⟨g, hgU, hgp⟩ := ((ht.eventually hU).and hne.eventually_cofinite_notMem).exists
    exact ⟨g • y, ⟨hgU, mem_orbit y g⟩, hgp⟩

end TauCeti
