/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Collapsing
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Limit sets of convergence groups

The *limit set* of a group acting on a topological space is the set of accumulation points of its
orbits. For a group with the convergence property on a compact Hausdorff space with at least three
points it is the closure of the set of points to which infinite sets of group elements collapse.
In particular it is closed. This fails for general actions by homeomorphisms.

## Main declarations

* `TauCeti.limitSet`: the limit set of an action.
* `TauCeti.map_mem_limitSet`: injective continuous equivariant maps send the limit set into the
  limit set; in particular the limit set grows with the group and is preserved by equivariant
  homeomorphisms.
* `TauCeti.smul_mem_limitSet_iff`: the limit set of an action by homeomorphisms is invariant.
* `TauCeti.closure_subset_limitSet`, `TauCeti.HasConvergenceProperty.limitSet_subset_closure`: the
  two inclusions between the limit set and the closure of the set of attracting points of infinite
  collapsing sets, under weaker hypotheses than their equality.
* `TauCeti.HasConvergenceProperty.limitSet_eq_closure`: under the convergence property on a compact,
  locally compact T1 space with at least three points, the limit set is the closure of the set of
  attracting points of infinite collapsing sets.
* `TauCeti.HasConvergenceProperty.isClosed_limitSet`: under the convergence property on a compact,
  locally compact T1 space, the limit set is closed.
* `TauCeti.IsCollapsing.limitSet_eq_singleton`: if a whole infinite group acting on a compact,
  locally compact T1 space with at least two points is collapsing for `(p, p)`, its limit set is
  `{p}`.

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

section Transfer

variable {H Z : Type*} [Group H] [MulAction H Z] [TopologicalSpace Z]

/-- An injective continuous equivariant map sends the limit set into the limit set. -/
theorem map_mem_limitSet {z : Z} (hz : z ∈ limitSet H Z) {φ : H → G} (f : Z →ₑ[φ] Y)
    (hf : Continuous f) (hfi : Injective f) : f z ∈ limitSet G Y := by
  obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hz
  refine mem_limitSet_iff.2 ⟨f y, (hy.map hf.continuousAt hfi).mono ?_⟩
  rw [map_principal, principal_mono]
  rintro _ ⟨_, hw, rfl⟩
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 hw
  exact map_smulₛₗ f g y ▸ mem_orbit (f y) (φ g)

/-- The limit set of a subgroup is contained in the limit set of the group. -/
theorem limitSet_subgroup_subset {S : Subgroup G} : limitSet S Y ⊆ limitSet G Y :=
  fun _ hx ↦ map_mem_limitSet hx
    (⟨id, fun g y ↦ Subgroup.smul_def g y⟩ : Y →ₑ[S.subtype] Y) continuous_id injective_id

/-- Equivariant homeomorphisms preserve the limit set. -/
theorem map_mem_limitSet_iff [MulAction G Z] (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = g • e y) : e x ∈ limitSet G Z ↔ x ∈ limitSet G Y := by
  let f : Y →[G] Z := ⟨e, he⟩
  refine ⟨fun h ↦ ?_, fun h ↦ map_mem_limitSet h f e.continuous e.injective⟩
  have := map_mem_limitSet h (f.inverse e.symm e.symm_apply_apply e.apply_symm_apply)
    e.symm.continuous e.symm.injective
  rwa [MulActionHom.inverse_apply, e.symm_apply_apply] at this

end Transfer

/-- The limit set of an action by homeomorphisms is invariant. -/
@[simp]
theorem smul_mem_limitSet_iff [ContinuousConstSMul G Y] (g : G) :
    g • x ∈ limitSet G Y ↔ x ∈ limitSet G Y := by
  -- Translation by `g` is equivariant along conjugation by `g`.
  have key (g : G) {x : Y} (hx : x ∈ limitSet G Y) : g • x ∈ limitSet G Y :=
    map_mem_limitSet hx (⟨(g • ·), fun h y ↦ by simp [mul_smul]⟩ : Y →ₑ[fun h ↦ g * h * g⁻¹] Y)
      (continuous_const_smul g) (MulAction.injective g)
  exact ⟨fun h ↦ inv_smul_smul g x ▸ key g⁻¹ h, key g⟩

/-- A finite group acting on a T1 space has empty limit set. -/
@[simp]
theorem limitSet_eq_empty_of_finite [Finite G] [T1Space Y] : limitSet G Y = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hx
  exact Set.Infinite.of_accPt hy (Finite.finite_mulAction_orbit y)

/-- On a compact space with at least three points, the limit set contains the closure of the set of
attracting points of infinite collapsing sets. -/
theorem closure_subset_limitSet [CompactSpace Y] (hY : 3 ≤ ENat.card Y) :
    closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b} ⊆ limitSet G Y := by
  intro x hx
  obtain ⟨p, hp⟩ := (nonempty_distinctTriples_iff (G := G)).2 hY
  rw [mem_distinctTriples_iff] at hp
  -- It suffices that the three orbits together accumulate at `x`.
  suffices h : AccPt x (𝓟 (orbit G (p 0)) ⊔ 𝓟 (orbit G (p 1)) ⊔ 𝓟 (orbit G (p 2))) by
    rw [accPt_sup, accPt_sup] at h
    rcases h with (h | h) | h
    exacts [mem_limitSet_iff.2 ⟨_, h⟩, mem_limitSet_iff.2 ⟨_, h⟩, mem_limitSet_iff.2 ⟨_, h⟩]
  rw [sup_principal, sup_principal, accPt_iff_nhds]
  intro U hU
  obtain ⟨b, hbU, Φ, hΦ, a, h⟩ := mem_closure_iff_nhds.1 hx _ (interior_mem_nhds.2 hU)
  have horb (g : G) (i : Fin 3) :
      g • p i ∈ orbit G (p 0) ∪ orbit G (p 1) ∪ orbit G (p 2) := by
    fin_cases i <;> simp
  -- Two of the three points differ from the repelling point.
  obtain ⟨i, hi, -⟩ := hp.exists_ne_and_ne hp (by decide) a a
  obtain ⟨j, hj, hji⟩ := hp.exists_ne_and_ne hp (by decide) a (p i)
  have := hΦ.cofinite_inf_principal_neBot
  have hbU : U ∈ 𝓝 b := mem_interior_iff_mem_nhds.1 hbU
  obtain ⟨g, hgi, hgj⟩ :=
    ((h.tendsto_smul hi).eventually hbU |>.and ((h.tendsto_smul hj).eventually hbU)).exists
  by_cases hgx : g • p i = x
  · exact ⟨g • p j, ⟨hgj, horb g j⟩,
      fun hgx' ↦ hji (MulAction.injective g (hgx'.trans hgx.symm))⟩
  · exact ⟨g • p i, ⟨hgi, horb g i⟩, hgx⟩

/-- Under the convergence property on a locally compact T1 space, every point of the limit set is a
limit of attracting points of infinite collapsing sets. The maps `y ↦ g • y` need not be
continuous. -/
theorem HasConvergenceProperty.limitSet_subset_closure [LocallyCompactSpace Y] [T1Space Y]
    (h : HasConvergenceProperty G Y) :
    limitSet G Y ⊆ closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b} := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hx
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds hU
  have hinf : {g : G | g • y ∈ V}.Infinite := hy.infinite_setOf_smul_mem hV
  obtain ⟨g, hg⟩ := hinf.nonempty
  -- Infinitely many elements of the group move `g • y ∈ V` into `V`; some of them collapse.
  have hinf' : {k : G | k • g • y ∈ V}.Infinite :=
    (hinf.image (mul_left_injective g⁻¹).injOn).mono <| by
      rintro _ ⟨k, hk, rfl⟩
      simpa [mul_smul] using hk
  obtain ⟨Φ, hΦ, hΦinf, a, b, hab⟩ := hasConvergenceProperty_def.1 h _ hinf'
  by_cases hya : g • y = a
  · exact ⟨a, hVU (hya ▸ hg), Φ⁻¹, infinite_inv.2 hΦinf, b, hab.inv⟩
  · refine ⟨b, hVU (by_contra fun hbV ↦ hΦinf ?_), Φ, hΦinf, a, hab⟩
    refine (isCollapsing_def.1 hab {g • y} V isCompact_singleton hVc
      (notMem_singleton_iff.2 (Ne.symm hya)) hbV).subset fun k hk ↦ ?_
    exact ⟨hk, k • g • y, ⟨g • y, rfl, rfl⟩, hΦ hk⟩

/-- For an action with the convergence property on a compact, locally compact T1 space with at least
three points, for example a compact Hausdorff space, the limit set is the closure of the set of
attracting points of infinite collapsing sets. -/
theorem HasConvergenceProperty.limitSet_eq_closure [CompactSpace Y] [LocallyCompactSpace Y]
    [T1Space Y] (h : HasConvergenceProperty G Y) (hY : 3 ≤ ENat.card Y) :
    limitSet G Y = closure {b : Y | ∃ Φ : Set G, Φ.Infinite ∧ ∃ a, IsCollapsing Φ a b} :=
  h.limitSet_subset_closure.antisymm (closure_subset_limitSet hY)

/-- The limit set of an action with the convergence property on a compact, locally compact T1 space,
for example a compact Hausdorff space, is closed. The maps `y ↦ g • y` need not be
continuous. -/
theorem HasConvergenceProperty.isClosed_limitSet [CompactSpace Y] [LocallyCompactSpace Y]
    [T1Space Y] (h : HasConvergenceProperty G Y) : IsClosed (limitSet G Y) := by
  rcases lt_or_ge (ENat.card Y) 3 with hY | hY
  · have : Finite Y := ENat.card_lt_top.1 (hY.trans (ENat.natCast_lt_top 3))
    exact (toFinite _).isClosed
  · exact h.limitSet_eq_closure hY ▸ isClosed_closure

/-- If an infinite group acting on a compact, locally compact T1 space with a second point is
collapsing for `(p, p)`, its limit set is `{p}`. -/
theorem IsCollapsing.limitSet_eq_singleton [Infinite G] [Nontrivial Y] [CompactSpace Y]
    [LocallyCompactSpace Y] [T1Space Y] {p : Y} (h : IsCollapsing (univ : Set G) p p) :
    limitSet G Y = {p} := by
  -- Only finitely many elements of the group move a given point into a compact set missing `p`.
  have hfin {V : Set Y} (hV : IsCompact V) (hpV : p ∉ V) (y : Y) : {g : G | g • y ∈ V}.Finite := by
    rcases eq_empty_or_nonempty {g : G | g • y ∈ V} with he | ⟨g₁, hg₁⟩
    · exact he ▸ finite_empty
    · refine ((isCollapsing_def.1 h V V hV hV hpV hpV).preimage
        (mul_left_injective g₁⁻¹).injOn).subset fun g hg ↦ ?_
      exact ⟨mem_univ _, g • y, ⟨g₁ • y, hg₁, by simp [mul_smul]⟩, hg⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
  · intro x hx
    obtain ⟨y, hy⟩ := mem_limitSet_iff.1 hx
    by_contra hxp
    obtain ⟨V, hV, hVp, hVc⟩ := local_compact_nhds (isOpen_ne.mem_nhds hxp)
    exact hy.infinite_setOf_smul_mem hV (hfin hVc (fun hp ↦ hVp hp rfl) y)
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
