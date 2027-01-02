/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Subcontinuum
import TauCeti.Topology.Arc.Separation
import TauCeti.Topology.JordanCurve.Separation

/-!
# Monotone maps and Jordan curves

A continuous map is called *monotone* when each of its point fibres is preconnected. This file
records two facts about such maps and Jordan curves.

The first concerns maps from a Jordan curve, and is the rigidity consequence needed by the
Carathéodory boundary correspondence: a monotone map from a Jordan curve to a `T₁` space whose
fibres have empty interior is injective.

The argument is intrinsic to the curve. A point fibre is compact by continuity and compactness of
the Jordan curve, and it is preconnected by monotonicity. If it had two points, the classification
of subcontinua of a Jordan curve in `TauCeti/Topology/JordanCurve/Subcontinuum.lean` would force it
to contain a relative open arc. Equivalently, the nowhere-dense criterion
`TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` makes every fibre a subsingleton.

This theorem is phrased for a map whose domain is the subtype `C`. Thus its fibres and their
interiors are taken in the topology of the curve itself, which is the natural form for boundary
maps and avoids an ambient-space side condition.

The second concerns Jordan curves in the image. If a locally path-connected Hausdorff space contains
no Jordan curve, then neither does the range of a closed map from it with preconnected fibres. Each
assumption on the space and on the map is needed:

* Local path-connectedness: the Warsaw circle, which is the closure of the graph of `sin (1 / x)`,
  `0 < x ≤ 1`, together with an arc from the point over `1` to a point of the limit segment that
  does not meet it otherwise, contains no Jordan curve. Collapsing the limit segment to a point
  gives a circle.
* The Hausdorff property: add to `[0, 1]` a point `m`, and let a set be open if its trace on
  `[0, 1]` is open and it contains `m` whenever it contains `0` or `1`. This space is compact and
  locally path-connected, and contains no Jordan curve, since `m` would be an isolated point of the
  curve. Identifying `0`, `1` and `m` gives a circle, and the fibre `{0, 1, m}` is connected.
* The map `t ↦ exp (2πit)` from `[0, 1)` to the circle is a continuous bijection, but not closed. On
  `[0, 1]` it is closed, but the fibre over `1` is `{0, 1}`.

## Main results

* `TauCeti.IsJordanCurve.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty` — a
  preconnected, interiorless point fibre of a continuous map from a Jordan curve is a subsingleton.
* `TauCeti.IsJordanCurve.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty` — a
  continuous map from a Jordan curve with preconnected, interiorless point fibres is injective.
* `TauCeti.IsJordanCurve.injective_iff_isPreconnected_fiber_of_interior_fiber_eq_empty` — under
  the same interior condition, monotonicity is equivalent to injectivity.
* `IsClosedMap.not_isJordanCurve` — if a locally path-connected Hausdorff space contains no Jordan
  curve, then a subset of the range of a closed map from it, over whose points the fibres are
  preconnected, is not a Jordan curve.

## References

* G. T. Whyburn, *Analytic Topology*, Ch. VII and Ch. VIII, (6.21).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
-/

public section

namespace TauCeti

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Rigidity

variable [T1Space Y] {C : Set X} {g : C → Y}

/-- **A preconnected interiorless fibre of a map from a Jordan curve is a subsingleton.** Let `C`
be a Jordan curve and `g : C → Y` a continuous map to a `T₁` space. If the fibre of `g` over `y` is
preconnected and has empty interior in `C`, then it has at most one point. -/
theorem IsJordanCurve.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty
    (hC : IsJordanCurve C) (hg : Continuous g) {y : Y}
    (hpre : IsPreconnected {x | g x = y}) (hinterior : interior {x | g x = y} = ∅) :
    {x | g x = y}.Subsingleton := by
  -- the fibre is closed, hence compact, and its complement is dense: it is a nowhere-dense
  -- subcontinuum of the Jordan curve
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hJ : IsJordanCurve (univ : Set C) := by
    obtain ⟨e⟩ := isJordanCurve_iff.mp hC
    exact isJordanCurve_iff.mpr ⟨(Homeomorph.Set.univ C).trans e⟩
  have hdense : Dense {x | g x = y}ᶜ := interior_eq_empty_iff_dense_compl.mp hinterior
  refine hJ.subsingleton_of_subset_closure_sdiff (subset_univ _)
    (isClosed_singleton.preimage hg).isCompact hpre ?_
  rw [← compl_eq_univ_sdiff, hdense.closure_eq]
  exact subset_univ _

/-- **A monotone map from a Jordan curve with interiorless fibres is injective.** Let `C` be a
Jordan curve and `g : C → Y` a continuous map to a `T₁` space. If every point fibre of `g` is
preconnected and has empty interior in `C`, then `g` is injective, by
`TauCeti.IsJordanCurve.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty`. -/
theorem IsJordanCurve.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty
    (hC : IsJordanCurve C) (hg : Continuous g)
    (hpre : ∀ y, IsPreconnected {x | g x = y})
    (hinterior : ∀ y, interior {x | g x = y} = ∅) : Function.Injective g := fun x _ hxy =>
  hC.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty hg (hpre (g x)) (hinterior (g x))
    rfl hxy.symm

/-- **For an interiorless-fibre map from a Jordan curve, monotonicity is equivalent to
injectivity.** The forward implication is
`TauCeti.IsJordanCurve.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty`. Conversely,
an injective map has empty or singleton point fibres, hence preconnected fibres; this direction
needs neither continuity nor the Jordan-curve hypothesis. -/
theorem IsJordanCurve.injective_iff_isPreconnected_fiber_of_interior_fiber_eq_empty
    (hC : IsJordanCurve C) (hg : Continuous g)
    (hinterior : ∀ y, interior {x | g x = y} = ∅) :
    Function.Injective g ↔ ∀ y, IsPreconnected {x | g x = y} := by
  constructor
  · intro hinj y
    have hsub : ({x | g x = y} : Set C).Subsingleton := by
      intro x hx z hz
      exact hinj (hx.trans hz.symm)
    exact hsub.isPreconnected
  · exact fun hpre ↦
      hC.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty hg hpre hinterior

end Rigidity

/-- **Monotone images contain no new Jordan curves.** Let `X` be a locally path-connected Hausdorff
space that contains no Jordan curve, and `f : X → Y` a closed map. A subset `C` of the range of `f`
over whose points the fibres of `f` are preconnected is not a Jordan curve. No continuity is needed,
and nothing is assumed about `Y`. -/
theorem _root_.IsClosedMap.not_isJordanCurve [T2Space X] [LocallyPathConnectedSpace X] {f : X → Y}
    {C : Set Y} (hf : IsClosedMap f) (hX : ∀ J : Set X, ¬ IsJordanCurve J)
    (hfib : ∀ y ∈ C, IsPreconnected (f ⁻¹' {y})) (hCf : C ⊆ range f) : ¬ IsJordanCurve C := by
  intro hC
  -- If `s` separates `a` from `b`, then `C` without the image of `s` is not connected.
  have hsep {s : Set X} {a b : X} (h : s.Separates a b) (ha : f a ∈ C \ f '' s)
      (hb : f b ∈ C \ f '' s) : ¬ IsPreconnected (C \ f '' s) := by
    rw [← compl_compl (C \ f '' s), not_isPreconnected_compl_iff_exists_separates]
    refine ⟨f a, f b, hf.separates_of_preimage (fun y hy ↦ hfib y (not_not.1 hy).1)
      (by rw [compl_compl]; exact sdiff_subset.trans hCf) (h.mono ?_ (not_not.2 ha) (not_not.2 hb))⟩
    exact fun x hx hx' ↦ hx'.2 (mem_image_of_mem f hx)
  -- So two points over distinct points of `C` are the ends of exactly one arc,
  have harc {a b : X} (ha : f a ∈ C) (hb : f b ∈ C) (hab : f a ≠ f b) :
      ∃! σ, IsArcBetween a b σ := by
    refine (existsUnique_isArcBetween_iff hX).2 ⟨?_, ne_of_apply_ne f hab⟩
    by_contra h
    refine hsep (s := ∅) (a := a) (b := b) ?_ (by simpa) (by simpa) ?_
    · simpa [isClosed_empty.separates_iff_not_joinedIn] using h
    · simpa using hC.isConnected.isPreconnected
  -- and `f` sends every point of this arc to `f a` or to `f b`.
  have hmap {a b : X} {σ : Set X} (hσ : IsArcBetween a b σ) (ha : f a ∈ C) (hb : f b ∈ C)
      (hab : f a ≠ f b) {p : X} (hp : p ∈ σ) : f p = f a ∨ f p = f b := by
    by_contra! h
    rw [hσ.eq_setOf_separates_iff.2 (harc ha hb hab)] at hp
    obtain rfl | rfl | hp := hp
    · exact h.1 rfl
    · exact h.2 rfl
    refine hsep hp ?_ ?_ ?_
    · simpa [ha] using h.1.symm
    · simpa [hb] using h.2.symm
    · simpa using (hC.isPathConnected_sdiff_singleton (f p)).isConnected.isPreconnected
  -- Three points of `C` give three arcs with a common point, which has no possible image.
  obtain ⟨y, hy, z, hz, hyz⟩ := not_subsingleton_iff.1 hC.not_subsingleton
  obtain ⟨w, hw, hwyz⟩ : (C \ {y, z}).Nonempty := by
    by_contra! h
    exact hC.not_isPreconnected_sdiff_pair hy hz hyz (h ▸ isPreconnected_empty)
  obtain ⟨a, rfl⟩ := hCf hy
  obtain ⟨b, rfl⟩ := hCf hz
  obtain ⟨c, rfl⟩ := hCf hw
  obtain ⟨hca, hcb⟩ : f c ≠ f a ∧ f c ≠ f b := by simpa using hwyz
  obtain ⟨ρ, hρ⟩ := (harc hy hz hyz).exists
  obtain ⟨σ, hσ⟩ := (harc hy hw hca.symm).exists
  obtain ⟨τ, hτ⟩ := (harc hw hz hcb).exists
  obtain ⟨p, hpρ, hpσ, hpτ⟩ := hσ.inter_inter_nonempty hτ hρ (harc hy hz hyz)
  grind [hmap hρ hy hz hyz hpρ, hmap hσ hy hw hca.symm hpσ, hmap hτ hw hz hcb hpτ]

end TauCeti
