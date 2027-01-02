/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Circle.Arc

/-!
# Two points cut a Jordan curve into two arcs

Removing one point from a Jordan curve leaves a path-connected set; removing two leaves exactly two
pieces. This file proves both, first for the model curve `Circle` and then for an arbitrary Jordan
curve by transport along the homeomorphism that `TauCeti.IsJordanCurve` provides.

## The argument on the circle

Both circle statements come straight out of Mathlib's arc API. For one point,
`Circle.isPathConnected_compl_singleton` is exactly the statement, and is used directly. For two
distinct points `z` and `w`,
Mathlib parametrizes the two arcs they determine by the paths `Circle.path z w` and
`Circle.path w z`, and records that the two ranges meet exactly in `{z, w}`
(`Circle.range_path_inter_range_path`) and that each open arc is the complement of the opposite
closed one (`Circle.compl_range_path`). So the two open arcs are complements of compact sets, hence
*open*, and they are path connected as continuous images of the interval `Set.Ioo 0 1`; openness is
what makes the pair a genuine separation rather than merely a partition.

## Use in the Carathéodory boundary correspondence

In Carathéodory's boundary correspondence, the injectivity half of the hard direction argues by
contradiction: if the continuous extension of a Riemann map identified two distinct points of the
bounding circle, those two points would cut the circle into two arcs, and the geometry of the image
would force the extension to be constant on one of them — which
`TauCeti.not_eqOn_const_inter_sphere_of_injOn` in
`TauCeti/Analysis/Complex/Conformal/ArcConstancy.lean` rules out. The cutting step, "two identified
boundary points cut the curve into two arcs", is a statement about the curve, not about the map.
Mathlib cuts the *circle*; what this file adds is the same cutting for an arbitrary Jordan curve,
which is the generality the argument needs, since it applies the cutting to `frontier Ω` — a Jordan
curve, not a circle — on the image side.

## Generality

The results on cutting a Jordan curve, `TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton` to
`TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair`, are for a subset of an arbitrary topological
space, as in `TauCeti/Topology/JordanCurve/Basic.lean`; no separation axiom is needed, because the
curve carries the subspace topology of a space homeomorphic to the circle and every hypothesis is
checked there. In particular the two arcs are compact, and closed in the curve, but they need not be
closed in the ambient space.

The two criteria for a space to contain no Jordan curve do restrict the ambient space. In
`TauCeti.not_isJordanCurve_of_forall_isClosed_isPreconnected_inter` it is an R₁ space: its
separation quotient is then Hausdorff, so that the two arcs of a Jordan curve in the quotient are
closed there. In `Set.not_isJordanCurve_of_linearOrder` it is a linear order in which `≤` is closed,
and such a space is Hausdorff.

The corollaries for a circle `Metric.sphere c r` of `ℂ` are the case the conformal layers consume.

## Main results

* `TauCeti.IsJordanCurve.isPathConnected_sdiff_singleton` — a Jordan curve minus a point is path
  connected; for a point of the curve it is an *open* arc — homeomorphic to a punctured circle, not
  to a closed interval — and in particular one point never separates the curve.
* `TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle` — two distinct points cut the
  circle into two disjoint nonempty open path-connected arcs.
* `TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` — the same for an arbitrary
  Jordan curve, together with the statement that the two arcs are its connected components: every
  preconnected subset of the cut curve lies in one of them.
* `TauCeti.IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair` — a Jordan curve
  is the union of two closed arcs meeting exactly in two given points.
* `TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair` — consequently two points always separate a
  Jordan curve.
* `TauCeti.not_isJordanCurve_of_forall_isClosed_isPreconnected_inter` — an R₁ space in which
  the intersection of any two closed preconnected sets is preconnected contains no Jordan curve.
* `Set.not_isJordanCurve_of_linearOrder` — a linear order with a topology in which `≤` is
  closed, such as the real line or the unit interval, contains no Jordan curve.
* `TauCeti.isPathConnected_sphere_sdiff_singleton`,
  `TauCeti.exists_isPathConnected_union_eq_sphere_sdiff_pair` and
  `TauCeti.not_isPreconnected_sphere_sdiff_pair` — the three statements for a circle of `ℂ`, the
  form in which the bounding circle of a disc is cut.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
-/

public section

namespace TauCeti

open Metric Set Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X} {p q : X} {r : ℝ}

/-! ## Cutting the circle -/

/-- **Two distinct points cut the circle into two arcs.** The complement of `{z, w}` is the union
of two disjoint nonempty open path-connected sets, namely the two open arcs
`Circle.path z w '' Ioo 0 1` and `Circle.path w z '' Ioo 0 1` that Mathlib cuts the circle into.

Openness is the substantive part: it says the two arcs are a *separation* of `{z, w}ᶜ`, so that no
connected subset of the cut circle can meet both, which is how the pair is used. Each open arc is
the complement of the opposite closed arc by `Circle.compl_range_path`, hence open because a range
of a path is compact; and the two closed arcs meet in `{z, w}` by
`Circle.range_path_inter_range_path`, which is the union statement. -/
theorem exists_isOpen_isPathConnected_union_eq_compl_pair_circle {z w : Circle} (hzw : z ≠ w) :
    ∃ A B : Set Circle, IsOpen A ∧ IsOpen B ∧ IsPathConnected A ∧ IsPathConnected B ∧
      Disjoint A B ∧ A ∪ B = ({z, w} : Set Circle)ᶜ :=
  ⟨_, _, Circle.isOpen_path_image_Ioo hzw, Circle.isOpen_path_image_Ioo hzw.symm,
    Circle.isPathConnected_path_image_Ioo z w, Circle.isPathConnected_path_image_Ioo w z,
    Circle.disjoint_path_image_Ioo hzw, Circle.path_image_Ioo_union hzw⟩

/-! ## Cutting a Jordan curve

The statements below are the circle statements carried across the parametrization
`TauCeti.jordanParam e` of a Jordan curve by the circle, whose properties — continuity,
injectivity, range, and that it is inducing — are in
`TauCeti/Topology/JordanCurve/Basic.lean`. -/

/-- **A Jordan curve minus a point is path connected**, being homeomorphic to the circle minus a
point (`Circle.isPathConnected_compl_singleton`). So a Jordan curve is *not* separated by any one of
its points; it takes two, by `TauCeti.IsJordanCurve.not_isPreconnected_sdiff_pair`. The point need
not lie on the curve: removing one that does not leaves the curve itself. -/
theorem IsJordanCurve.isPathConnected_sdiff_singleton (h : IsJordanCurve C) (p : X) :
    IsPathConnected (C \ {p}) := by
  by_cases hp : p ∈ C
  · obtain ⟨e⟩ := isJordanCurve_iff.mp h
    have himg : jordanParam e '' ({e ⟨p, hp⟩}ᶜ) = C \ {p} := by
      rw [compl_eq_univ_sdiff, image_sdiff (jordanParam_injective e), image_univ, image_singleton,
        range_jordanParam, jordanParam_apply_apply]
    exact himg ▸ (Circle.isPathConnected_compl_singleton _).image'
      (continuous_jordanParam e).continuousOn
  · rw [sdiff_singleton_eq_self hp]
    exact h.isPathConnected

/-- **Two distinct points cut a Jordan curve into two arcs.** For `p ≠ q` on a Jordan curve `C`
there are two disjoint path-connected sets `A` and `B` with `A ∪ B = C \ {p, q}`, and they are the
connected components of the cut curve: every preconnected subset of `C \ {p, q}` lies inside one of
them.

The last clause is what makes the pair canonical, and is the form the Carathéodory boundary
argument uses: a connected set that avoids `p` and `q` cannot get from one arc to the other. It
comes from openness of the two arcs of the circle in
`TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle`, transported along the
parametrization, which is an inducing map, so preconnectedness may be tested upstairs. -/
theorem IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair (h : IsJordanCurve C) (hp : p ∈ C)
    (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ A B : Set X, IsPathConnected A ∧ IsPathConnected B ∧ Disjoint A B ∧ A ∪ B = C \ {p, q} ∧
      ∀ ⦃S : Set X⦄, S ⊆ C \ {p, q} → IsPreconnected S → S ⊆ A ∨ S ⊆ B := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  set g := jordanParam e with hg
  have hinj : Function.Injective g := jordanParam_injective e
  have hrange : range g = C := range_jordanParam e
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  obtain ⟨A₀, B₀, hA₀o, hB₀o, hA₀c, hB₀c, hdisj, hunion⟩ :=
    exists_isOpen_isPathConnected_union_eq_compl_pair_circle hzw
  have himg : g '' (A₀ ∪ B₀) = C \ {p, q} := by
    rw [hunion, compl_eq_univ_sdiff, image_sdiff hinj, image_univ, hrange]
    congr 1
    rw [image_insert_eq, image_singleton, hg, jordanParam_apply_apply, jordanParam_apply_apply]
  refine ⟨g '' A₀, g '' B₀, hA₀c.image' (continuous_jordanParam e).continuousOn,
    hB₀c.image' (continuous_jordanParam e).continuousOn,
    Set.disjoint_image_of_injective hinj hdisj, by rwa [← image_union], fun S hS hSc => ?_⟩
  have hSr : S ⊆ range g := hrange ▸ hS.trans sdiff_subset
  have hpre : IsPreconnected (g ⁻¹' S) := by
    rw [← (isInducing_jordanParam e).isPreconnected_image, image_preimage_eq_of_subset hSr]
    exact hSc
  have hsub : g ⁻¹' S ⊆ A₀ ∪ B₀ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : g x ∈ g '' (A₀ ∪ B₀) := himg ▸ hS hx
    exact hinj hxy ▸ hy
  rcases hpre.subset_or_subset hA₀o hB₀o hdisj hsub with hc | hc
  · exact Or.inl (by rw [← image_preimage_eq_of_subset hSr]; exact image_mono hc)
  · exact Or.inr (by rw [← image_preimage_eq_of_subset hSr]; exact image_mono hc)

/-- **Two points separate a Jordan curve.** Removing two distinct points from a Jordan curve leaves
a set that is not preconnected: it splits into the two arcs of
`TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair`, each of which is nonempty, and a
preconnected set lying in one of them cannot contain the other. -/
theorem IsJordanCurve.not_isPreconnected_sdiff_pair (h : IsJordanCurve C) (hp : p ∈ C) (hq : q ∈ C)
    (hpq : p ≠ q) : ¬ IsPreconnected (C \ {p, q}) := by
  obtain ⟨A, B, hAc, hBc, hdisj, hunion, hdich⟩ :=
    h.exists_isPathConnected_union_eq_sdiff_pair hp hq hpq
  intro hcon
  obtain ⟨x, hx⟩ := hAc.nonempty
  obtain ⟨y, hy⟩ := hBc.nonempty
  rcases hdich subset_rfl hcon with hc | hc
  · exact Set.disjoint_left.mp hdisj (hc (hunion ▸ mem_union_right _ hy)) hy
  · exact Set.disjoint_left.mp hdisj hx (hc (hunion ▸ mem_union_left _ hx))

/-- **A Jordan curve is the union of two closed arcs meeting in two given points.** For `p ≠ q` on
a Jordan curve `C` there are compact connected sets `A` and `B` with `A ∪ B = C` and
`A ∩ B = {p, q}`: the images of the closed arcs `Circle.path z w` and `Circle.path w z` of the
circle, where `z` and `w` correspond to `p` and `q`. For `p = q` take `A = C` and `B = {p}`. -/
theorem IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair (h : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) :
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = C ∧ A ∩ B = {p, q} := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨C, {p}, h.isCompact, isCompact_singleton, h.isConnected, isConnected_singleton,
      union_eq_self_of_subset_right (singleton_subset_iff.2 hp),
      by simpa using inter_eq_right.2 (singleton_subset_iff.2 hp)⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  set z := e ⟨p, hp⟩
  set w := e ⟨q, hq⟩
  have hg := continuous_jordanParam e
  refine ⟨jordanParam e '' range (Circle.path z w), jordanParam e '' range (Circle.path w z),
    (isCompact_range (Circle.path z w).continuous).image hg,
    (isCompact_range (Circle.path w z).continuous).image hg,
    (isConnected_range (Circle.path z w).continuous).image _ hg.continuousOn,
    (isConnected_range (Circle.path w z).continuous).image _ hg.continuousOn, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hzw, image_univ, range_jordanParam]
  · rw [← image_inter (jordanParam_injective e), Circle.range_path_inter_range_path hzw,
      image_pair, jordanParam_apply_apply, jordanParam_apply_apply]

/-- An R₁ space, for instance a Hausdorff space, in which the intersection of any two closed
preconnected sets is preconnected contains no Jordan curve. -/
theorem not_isJordanCurve_of_forall_isClosed_isPreconnected_inter [R1Space X]
    (h : ∀ ⦃s t : Set X⦄, IsClosed s → IsClosed t → IsPreconnected s → IsPreconnected t →
      IsPreconnected (s ∩ t)) (C : Set X) : ¬ IsJordanCurve C := by
  have hmk : IsInducing (SeparationQuotient.mk : X → _) := SeparationQuotient.isInducing_mk
  -- it is enough to consider a Jordan curve in the separation quotient, which is Hausdorff
  refine (hmk.forall_not_isJordanCurve_iff SeparationQuotient.surjective_mk).1 (fun D hD ↦ ?_) C
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.1 hD.not_subsingleton
  obtain ⟨A, B, hA, hB, hAc, hBc, -, hAB⟩ :=
    hD.exists_isCompact_isConnected_union_eq_inter_eq_pair hp hq
  have hpre (s : Set (SeparationQuotient X)) :
      IsPreconnected (SeparationQuotient.mk ⁻¹' s) ↔ IsPreconnected s := by
    rw [← hmk.isPreconnected_image, image_preimage_eq s SeparationQuotient.surjective_mk]
  have hc := h (hA.isClosed.preimage hmk.continuous) (hB.isClosed.preimage hmk.continuous)
    ((hpre A).2 hAc.isPreconnected) ((hpre B).2 hBc.isPreconnected)
  rw [← preimage_inter, hpre, hAB] at hc
  exact hc.infinite_of_nontrivial (nontrivial_pair hpq) (toFinite _)

/-! ## Linear orders -/

/-- **A linear order contains no Jordan curve.** This holds for every topology on the order in which
the relation `≤` is closed, in particular for the order topology, and so for the real line and for
its subspaces. -/
theorem _root_.Set.not_isJordanCurve_of_linearOrder {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderClosedTopology α] (C : Set α) : ¬ IsJordanCurve C := by
  intro h
  -- no point lies between two points of `C`, since removing it would disconnect `C`
  have key {a b m : α} (ha : a ∈ C) (hb : b ∈ C) (ham : a < m) (hmb : m < b) : False :=
    ((h.isPathConnected_sdiff_singleton m).isConnected.isPreconnected.Icc_subset
      ⟨ha, ham.ne⟩ ⟨hb, hmb.ne'⟩ ⟨ham.le, hmb.le⟩).2 rfl
  obtain ⟨p, hp, q, hq, hpq⟩ := (not_subsingleton_iff.1 h.not_subsingleton).exists_lt
  obtain ⟨r, hr, hrpq⟩ : (C \ {p, q}).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦
    h.not_isPreconnected_sdiff_pair hp hq hpq.ne (h0 ▸ isPreconnected_empty)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hrpq
  rcases lt_or_gt_of_ne hrpq.1 with hrp | hpr
  · exact key hr hq hrp hpq
  rcases lt_or_gt_of_ne hrpq.2 with hrq | hqr
  · exact key hp hq hpr hrq
  · exact key hp hr hpq hqr

/-! ## The circles of `ℂ` -/

/-- Two distinct points on a sphere force the radius to be positive: a sphere of nonpositive radius
has at most one point, by `Metric.subsingleton_sphere`. -/
private lemma radius_pos_of_mem_sphere_of_ne {γ : Type*} [MetricSpace γ] {x y c : γ}
    (hx : x ∈ sphere c r) (hy : y ∈ sphere c r) (hxy : x ≠ y) : 0 < r :=
  not_le.mp fun hr => hxy (subsingleton_sphere c hr hx hy)

/-- **A circle of `ℂ` minus a point is path connected**, being a Jordan curve
(`TauCeti.isJordanCurve_sphere`). This is the boundary circle of a disc with one boundary point
removed, the set the Carathéodory boundary argument works on; the removed point need not lie on the
circle. -/
theorem isPathConnected_sphere_sdiff_singleton (c : ℂ) (hr : 0 < r) (z : ℂ) :
    IsPathConnected (sphere c r \ {z}) :=
  (isJordanCurve_sphere c hr).isPathConnected_sdiff_singleton z

/-- **Two points cut a circle of `ℂ` into two arcs.** This is
`TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` for the bounding circle of a
disc, which is the curve the Carathéodory boundary argument cuts: a connected set of boundary
points avoiding `z` and `w` lies in one of the two arcs they determine.

No positivity hypothesis on `r` is needed: two distinct points of `Metric.sphere c r` already force
`0 < r`. -/
theorem exists_isPathConnected_union_eq_sphere_sdiff_pair (c : ℂ) {z w : ℂ}
    (hz : z ∈ sphere c r) (hw : w ∈ sphere c r) (hzw : z ≠ w) :
    ∃ A B : Set ℂ, IsPathConnected A ∧ IsPathConnected B ∧ Disjoint A B ∧
      A ∪ B = sphere c r \ {z, w} ∧
      ∀ ⦃S : Set ℂ⦄, S ⊆ sphere c r \ {z, w} → IsPreconnected S → S ⊆ A ∨ S ⊆ B :=
  have hr : 0 < r := radius_pos_of_mem_sphere_of_ne hz hw hzw
  (isJordanCurve_sphere c hr).exists_isPathConnected_union_eq_sdiff_pair hz hw hzw

/-- **Two points separate a circle of `ℂ`**: removing two distinct points of `Metric.sphere c r`
leaves a set that is not preconnected. As above, `0 < r` follows from the two points being
distinct. -/
theorem not_isPreconnected_sphere_sdiff_pair (c : ℂ) {z w : ℂ} (hz : z ∈ sphere c r)
    (hw : w ∈ sphere c r) (hzw : z ≠ w) : ¬ IsPreconnected (sphere c r \ {z, w}) :=
  have hr : 0 < r := radius_pos_of_mem_sphere_of_ne hz hw hzw
  (isJordanCurve_sphere c hr).not_isPreconnected_sdiff_pair hz hw hzw

end TauCeti
