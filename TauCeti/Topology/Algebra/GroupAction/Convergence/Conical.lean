/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Collapsing
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.DiscreteSubset

/-!
# Conical points of group actions

A point `p` of a space with an action of a group `G` is *conical* if some sequence of elements of
`G` moves `p` towards a point `a` and every other point towards a single point `b ≠ a`. For the
action of a discrete group of isometries of the hyperbolic space `ℍⁿ`, for `n ≥ 2`, on the boundary
at infinity, these are the points approached by an orbit within bounded distance of a geodesic ray;
this characterization is not formalized here.

The definition is meant for actions by homeomorphisms on compact metrizable spaces with at least
three points. On such a space the elements of the sequence leave every finite subset of the group,
so finite groups have no conical points. On a space with two points, both points are conical for
every action.

## Main declarations

* `TauCeti.IsConicalPoint`: conical points.
* `TauCeti.IsConicalPoint.map`: bijective continuous equivariant maps preserve conical points; in
  particular the set of conical points grows with the group.
* `TauCeti.isConicalPoint_smul_iff`: the set of conical points is invariant.
* `TauCeti.isConicalPoint_of_card_eq_two`: one injective map makes both points of a
  two-point space conical.
* `TauCeti.isConicalPoint_iff_card_eq_two_of_finite_orbits`: for a nonempty family of injections
  on a T1 space with finite orbits away from `p`, the point `p` is conical exactly when the space
  has two points.
* `TauCeti.tendsto_cofinite_of_forall_ne_tendsto_smul`: on a T1 space with at least three points, a
  family of group elements moving all points but one towards a single point leaves every finite
  subset of the group.
* `TauCeti.IsCollapsing.not_isConicalPoint`: on a T1 space with at least three points, there are no
  conical points if the whole group is collapsing for a pair `(p, p)`. An example is a group of
  translations of `ℝⁿ`, for `n ≥ 1`, that acts properly discontinuously, on the one-point
  compactification.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
  Publ. Math. IHÉS 141 (2025), Definition 6.7.
-/

public section

open Filter Function Set Topology

namespace TauCeti

variable {G H Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A point `p` is conical if there are a sequence `γ` in `G` and points `a ≠ b` such that
`γ n • p` tends to `a` and `γ n • y` tends to `b` for every `y ≠ p`. -/
def IsConicalPoint (G : Type*) [SMul G Y] (p : Y) : Prop :=
  ∃ (γ : ℕ → G) (a b : Y), a ≠ b ∧ Tendsto (fun n ↦ γ n • p) atTop (𝓝 a) ∧
    ∀ y ≠ p, Tendsto (fun n ↦ γ n • y) atTop (𝓝 b)

/-- The defining characterization of a conical point. -/
theorem isConicalPoint_def [SMul G Y] {p : Y} : IsConicalPoint G p ↔
    ∃ (γ : ℕ → G) (a b : Y), a ≠ b ∧ Tendsto (fun n ↦ γ n • p) atTop (𝓝 a) ∧
      ∀ y ≠ p, Tendsto (fun n ↦ γ n • y) atTop (𝓝 b) :=
  Iff.rfl

/-- A bijective continuous map that is equivariant along any map of the acting types sends conical
points to conical points. -/
theorem IsConicalPoint.map [SMul G Y] [SMul H Z] {p : Y} (hp : IsConicalPoint G p) {φ : G → H}
    (f : Y →ₑ[φ] Z) (hf : Continuous f) (hfb : Bijective f) : IsConicalPoint H (f p) := by
  obtain ⟨γ, a, b, hab, ha, hb⟩ := hp
  refine ⟨φ ∘ γ, f a, f b, hfb.injective.ne hab, ?_, hfb.surjective.forall.2 fun y hy ↦ ?_⟩
  · simpa only [comp_def, map_smulₛₗ] using (hf.tendsto a).comp ha
  · simpa only [comp_def, map_smulₛₗ] using (hf.tendsto b).comp (hb y fun h ↦ hy (h ▸ rfl))

/-- Being a conical point is invariant under homeomorphisms that are equivariant along a surjective
map of the acting types. -/
theorem isConicalPoint_congr [SMul G Y] [SMul H Z] {φ : G → H} (hφ : Surjective φ) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) {p : Y} :
    IsConicalPoint H (e p) ↔ IsConicalPoint G p := by
  let f : Y →ₑ[φ] Z := ⟨e, he⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f e.continuous e.bijective⟩
  exact e.symm_apply_apply p ▸ h.map (f.inverse' e.symm (rightInverse_surjInv hφ) e.left_inv
    e.right_inv) e.symm.continuous e.symm.bijective

/-- If some element acts injectively on a two-point space, every point is conical.
For a monoid action the identity acts injectively. -/
theorem isConicalPoint_of_card_eq_two [SMul G Y] (g : G) (hg : Injective (g • · : Y → Y))
    (hY : Nat.card Y = 2) (p : Y) : IsConicalPoint G p := by
  obtain ⟨q, hq, hpq⟩ := (Nat.card_eq_two_iff' p).1 hY
  refine ⟨fun _ ↦ g, g • p, g • q, hg.ne hq.symm, tendsto_const_nhds, fun y hy ↦ ?_⟩
  rw [hpq y hy]
  exact tendsto_const_nhds

/-- Let `G` be a nonempty family of injective maps on a T1 space `Y`. If every point other
than `p` has finite orbit, then `p` is conical if and only if `Y` has exactly two points. -/
theorem isConicalPoint_iff_card_eq_two_of_finite_orbits [Nonempty G] [SMul G Y]
    [IsLeftCancelSMul G Y] [T1Space Y] {p : Y}
    (hfin : ∀ y ≠ p, (MulAction.orbit G y).Finite) :
    IsConicalPoint G p ↔ Nat.card Y = 2 := by
  constructor
  case mpr =>
    intro hY
    obtain ⟨g⟩ := ‹Nonempty G›
    exact isConicalPoint_of_card_eq_two g (fun x y ↦ IsLeftCancelSMul.left_cancel g x y) hY p
  rintro ⟨γ, a, b, hab, -, hb⟩
  have h : ∀ y ≠ p, ∀ᶠ n in atTop, γ n • y = b := fun y hy ↦
    ((hb y hy).eventually ((hfin y hy).eventually_mem_imp_specializes b)).mono fun n hn ↦
      (hn (MulAction.mem_orbit y (γ n))).eq
  have : Nontrivial Y := ⟨a, b, hab⟩
  obtain ⟨q, hq⟩ := exists_ne p
  refine (Nat.card_eq_two_iff' p).mpr ⟨q, hq, fun y hy ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((h y hy).and (h q hq)).exists
  exact IsLeftCancelSMul.left_cancel (γ n) y q (hn.trans hn'.symm)

variable [Group G] [MulAction G Y] {p : Y}

/-- A conical point for a subgroup is conical for the group. -/
theorem IsConicalPoint.of_subgroup {S : Subgroup G} (hp : IsConicalPoint S p) :
    IsConicalPoint G p :=
  hp.map (⟨id, fun g y ↦ Subgroup.smul_def g y⟩ : Y →ₑ[S.subtype] Y) continuous_id bijective_id

/-- A translate of a conical point is conical. -/
theorem IsConicalPoint.smul (hp : IsConicalPoint G p) (g : G) : IsConicalPoint G (g • p) := by
  obtain ⟨γ, a, b, hab, ha, hb⟩ := hp
  refine ⟨fun n ↦ γ n * g⁻¹, a, b, hab, by simpa [mul_smul] using ha, fun y hy ↦ ?_⟩
  simpa only [mul_smul] using hb (g⁻¹ • y) fun h ↦ hy (inv_smul_eq_iff.1 h)

/-- The set of conical points of a group action is invariant. The elements of the group need not act
by homeomorphisms. -/
@[simp]
theorem isConicalPoint_smul_iff (g : G) : IsConicalPoint G (g • p) ↔ IsConicalPoint G p :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- On a T1 space with at least three points, a family of group elements moving all points but one
towards a single point along a filter leaves every finite subset of the group. -/
theorem tendsto_cofinite_of_forall_ne_tendsto_smul [T1Space Y] (hY : 3 ≤ ENat.card Y) {ι : Type*}
    {l : Filter ι} {γ : ι → G} {b : Y} (hb : ∀ y ≠ p, Tendsto (fun i ↦ γ i • y) l (𝓝 b)) :
    Tendsto γ l cofinite := by
  refine le_cofinite_iff_eventually_ne.2 fun g ↦ eventually_map.2 ?_
  by_contra hg
  simp only [not_eventually, not_not] at hg
  -- An element `g` occurring frequently along the filter moves all points other than `p` to `b`.
  have hgb (y : Y) (hy : y ≠ p) : g • y = b := by
    by_contra hne
    obtain ⟨n, hn, hn'⟩ := (hg.and_eventually ((hb y hy).eventually_ne (Ne.symm hne))).exists
    exact hn' (hn ▸ rfl)
  obtain ⟨t, ht⟩ := (nonempty_distinctTriples_iff (G := G)).2 hY
  rw [mem_distinctTriples_iff] at ht
  obtain ⟨i, hi, -⟩ := ht.exists_ne_and_ne ht (by decide) p p
  obtain ⟨j, hj, hji⟩ := ht.exists_ne_and_ne ht (by decide) p (t i)
  exact hji (MulAction.injective g ((hgb _ hj).trans (hgb _ hi).symm))

/-- If the whole group is collapsing for a pair `(q, q)`, there are no conical points, on a T1 space
with at least three points. -/
theorem IsCollapsing.not_isConicalPoint [T1Space Y] {q : Y}
    (h : IsCollapsing (univ : Set G) q q) (hY : 3 ≤ ENat.card Y) : ¬ IsConicalPoint G p := by
  rintro ⟨γ, a, b, hab, ha, hb⟩
  have hγ := tendsto_cofinite_of_forall_ne_tendsto_smul hY hb
  -- A limit of points `γ n • y` can only be `q`: otherwise the limit and the points with large `n`
  -- form a compact set missing `q`.
  have key {c y : Y} (hc : Tendsto (fun n ↦ γ n • y) atTop (𝓝 c)) : c = q := by
    by_contra hcq
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_ne hcq)
    have hK := (hc.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
    have hq : q ∉ insert c (range ((fun n ↦ γ n • y) ∘ (· + N))) := by
      rintro (hq | ⟨n, hn⟩)
      exacts [hcq hq.symm, hN (n + N) (Nat.le_add_left N n) hn]
    obtain ⟨n, hn, hNn⟩ := ((hγ.eventually
      (h.finite_setOf_smul_mem hK hq y).eventually_cofinite_notMem).and
        (eventually_ge_atTop N)).exists
    exact hn (.inr ⟨n - N, by simp [Nat.sub_add_cancel hNn]⟩)
  have : Nontrivial Y := ⟨a, b, hab⟩
  obtain ⟨y, hy⟩ := exists_ne p
  exact hab ((key ha).trans (key (hb y hy)).symm)

/-- A finite group acting on a T1 space with at least three points has no conical points. -/
theorem not_isConicalPoint_of_finite [Finite G] [T1Space Y] (hY : 3 ≤ ENat.card Y) :
    ¬ IsConicalPoint G p :=
  ((toFinite univ).isCollapsing p p).not_isConicalPoint hY

end TauCeti
