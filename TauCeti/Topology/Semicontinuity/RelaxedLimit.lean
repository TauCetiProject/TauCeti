/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Semicontinuity.Envelope

/-!
# Half-relaxed limits

Let `u i : X → β` be a family of functions indexed by a type with a filter `l`, and `s ⊆ X`. The
*upper half-relaxed limit* of `u` along `l`, relative to `s`, is
`ū(x) = limsup_{i → l, y → x, y ∈ s} u i y`, and the *lower half-relaxed limit* is the
corresponding `liminf`. They were introduced by Barles and Perthame to pass to the limit in
viscosity solutions without any compactness: a uniform bound suffices for the upper limit to be
upper semicontinuous on `s`, the lower limit to be lower semicontinuous, and the lower limit to be
at most the upper one. If the family is constant they are the semicontinuous envelopes
`Set.upperEnvelope` and `Set.lowerEnvelope`.

The replacement for uniform convergence is the one-sided estimate
`IsCompact.exists_pos_eventually_add_lt`: if `ū < g` on a compact set `t ⊆ s`, for a continuous
function `g`, then eventually along `l` one has `u i + δ < g` on `t`, for some `δ > 0`.

## Main definitions

* `TauCeti.upperRelaxedLimit l u s`, `TauCeti.lowerRelaxedLimit l u s`: the half-relaxed limits.

## Main statements

* `TauCeti.upperSemicontinuousOn_upperRelaxedLimit` and
  `TauCeti.lowerSemicontinuousOn_lowerRelaxedLimit`: semicontinuity on `s`.
* `TauCeti.upperRelaxedLimit_le`, `TauCeti.le_upperRelaxedLimit`, and their duals: a uniform bound
  passes to the half-relaxed limits.
* `TauCeti.lowerRelaxedLimit_le_upperRelaxedLimit`: comparison on `s`.
* `TauCeti.upperRelaxedLimit_neg`, `TauCeti.lowerRelaxedLimit_neg`: duality, for real functions.
* `TauCeti.abs_upperRelaxedLimit_le`,
  `TauCeti.upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le` and their counterparts for the
  lower limit: bounds and semicontinuity for uniformly bounded real families.
* `IsCompact.exists_pos_eventually_add_lt`: the one-sided uniform estimate on compact sets.

## References

* G. Barles and B. Perthame, *Discontinuous solutions of deterministic optimal stopping time
  problems*, RAIRO Modél. Math. Anal. Numér. 21 (1987), 557–579.
* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §6.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

section Lattice

variable {ι X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLattice β] {l : Filter ι}
  {u : ι → X → β} {s : Set X} {x : X} {c : β}

/-- The **upper half-relaxed limit** `limsup_{i → l, y → x, y ∈ s} u i y` of the family `u` along
`l`, relative to `s`. It is meaningful where `u` is bounded along `l ×ˢ 𝓝[s] x`. -/
@[to_dual lowerRelaxedLimit
  /-- The **lower half-relaxed limit** `liminf_{i → l, y → x, y ∈ s} u i y` of the family
`u` along `l`, relative to `s`. It is meaningful where `u` is bounded along `l ×ˢ 𝓝[s] x`. -/]
noncomputable def upperRelaxedLimit (l : Filter ι) (u : ι → X → β) (s : Set X) (x : X) : β :=
  limsup (fun p : ι × X ↦ u p.1 p.2) (l ×ˢ 𝓝[s] x)

@[to_dual lowerRelaxedLimit_def]
theorem upperRelaxedLimit_def (l : Filter ι) (u : ι → X → β) (s : Set X) (x : X) :
    upperRelaxedLimit l u s x = limsup (fun p : ι × X ↦ u p.1 p.2) (l ×ˢ 𝓝[s] x) := (rfl)

/-- The upper half-relaxed limit of a constant family is the upper semicontinuous envelope. -/
@[to_dual (attr := simp) lowerRelaxedLimit_const
  /-- The lower half-relaxed limit of a constant family is the lower semicontinuous envelope. -/]
theorem upperRelaxedLimit_const (l : Filter ι) [l.NeBot] (v : X → β) (s : Set X) :
    upperRelaxedLimit l (fun _ ↦ v) s = s.upperEnvelope v := by
  ext x
  exact (limsup_comp v Prod.snd (l ×ˢ 𝓝[s] x)).trans (by rw [map_snd_prod, Set.upperEnvelope_def])

/-- A property that holds on `s`, eventually along `l`, holds eventually along the filter of the
half-relaxed limits at every point. -/
theorem eventually_prod_nhdsWithin_of_forall_mem {p : ι → X → Prop}
    (h : ∀ᶠ i in l, ∀ y ∈ s, p i y) (x : X) : ∀ᶠ q in l ×ˢ 𝓝[s] x, p q.1 q.2 :=
  (h.prod_mk self_mem_nhdsWithin).mono fun _ hq ↦ hq.1 _ hq.2

/-- An upper bound `c` for `u i` on `s`, eventually along `l`, is an upper bound for the upper
half-relaxed limit, where `u` is cobounded above. -/
@[to_dual le_lowerRelaxedLimit
  /-- A lower bound `c` for `u i` on `s`, eventually along `l`, is a lower bound for the lower
  half-relaxed limit, where `u` is cobounded below. -/]
theorem upperRelaxedLimit_le
    (hb : IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (h : ∀ᶠ i in l, ∀ y ∈ s, u i y ≤ c) : upperRelaxedLimit l u s x ≤ c :=
  limsup_le_of_le hb (eventually_prod_nhdsWithin_of_forall_mem h x)

/-- At points of `s`, a lower bound `c` for `u i` on `s`, eventually along `l`, is a lower bound for
the upper half-relaxed limit, where `u` is bounded above. -/
@[to_dual lowerRelaxedLimit_le
  /-- At points of `s`, an upper bound `c` for `u i` on `s`, eventually along `l`, is an upper bound
  for the lower half-relaxed limit, where `u` is bounded below. -/]
theorem le_upperRelaxedLimit [l.NeBot] (hx : x ∈ s)
    (hb : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (h : ∀ᶠ i in l, ∀ y ∈ s, c ≤ u i y) : c ≤ upperRelaxedLimit l u s x :=
  have := nhdsWithin_neBot_of_mem hx
  le_limsup_of_frequently_le (eventually_prod_nhdsWithin_of_forall_mem h x).frequently hb

/-- At points of `s` where `u` is bounded, the lower half-relaxed limit is at most the upper one. -/
theorem lowerRelaxedLimit_le_upperRelaxedLimit [l.NeBot] (hx : x ∈ s)
    (hle : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hge : IsBoundedUnder (· ≥ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2) :
    lowerRelaxedLimit l u s x ≤ upperRelaxedLimit l u s x :=
  have := nhdsWithin_neBot_of_mem hx
  liminf_le_limsup hle hge

end Lattice

section LinearOrder

variable {ι X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder β] {l : Filter ι}
  {u : ι → X → β} {s : Set X}

/-- The upper half-relaxed limit is upper semicontinuous on `s`, if `u` is bounded above and
cobounded above along the filters of the half-relaxed limit at the points of `s`. -/
@[to_dual
  /-- The lower half-relaxed limit is lower semicontinuous on `s`, if `u` is bounded below and
  cobounded below along the filters of the half-relaxed limit at the points of `s`. -/]
theorem upperSemicontinuousOn_upperRelaxedLimit
    (hb : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hc : ∀ x ∈ s, IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2) :
    UpperSemicontinuousOn (upperRelaxedLimit l u s) s := by
  intro x hx c hxc
  obtain ⟨d, hd, e, hec, hsep⟩ := hxc.exists_disjoint_Iio_Ioi
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    eventually_prod_iff.1 (eventually_lt_of_limsup_lt (hd : _ < d) (hb x hx))
  filter_upwards [eventually_eventually_nhdsWithin.2 hq, self_mem_nhdsWithin] with y hy hys
  refine (limsup_le_of_le (hc y hys) ((hp.prod_mk hy).mono fun z hz ↦ ?_)).trans_lt hec
  exact le_of_forall_gt (hsep _ (hpq hz.1 hz.2))

end LinearOrder

/-! ### Real functions -/

section Real

variable {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {u : ι → X → ℝ} {s : Set X}

/-- The upper half-relaxed limit of `-u` is the negative of the lower one of `u`. -/
theorem upperRelaxedLimit_neg (l : Filter ι) (u : ι → X → ℝ) (s : Set X) (x : X) :
    upperRelaxedLimit l (fun i y ↦ -u i y) s x = -lowerRelaxedLimit l u s x := by
  rw [upperRelaxedLimit_def, lowerRelaxedLimit_def, limsup_eq, liminf_eq, ← Real.sInf_neg]
  congr 1 with a
  simp only [mem_ofPred_eq, Set.mem_neg, neg_le]

/-- The lower half-relaxed limit of `-u` is the negative of the upper one of `u`. -/
theorem lowerRelaxedLimit_neg (l : Filter ι) (u : ι → X → ℝ) (s : Set X) (x : X) :
    lowerRelaxedLimit l (fun i y ↦ -u i y) s x = -upperRelaxedLimit l u s x := by
  simpa using (congrArg Neg.neg (upperRelaxedLimit_neg l (fun i y ↦ -u i y) s x)).symm

/-- A family that is uniformly bounded on `s`, eventually along `l`, is bounded above along the
filters of the half-relaxed limits. -/
theorem isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) (x : X) :
    IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  isBoundedUnder_of_eventually_le
    ((eventually_prod_nhdsWithin_of_forall_mem h x).mono fun _ hp ↦ (abs_le.1 hp).2)

section Bounded

variable [l.NeBot] {C : ℝ} (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) {x : X}
include h

/-- A family that is uniformly bounded on `s`, eventually along `l`, is cobounded above along the
filters of the half-relaxed limits at the points of `s`. -/
theorem isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le (hx : x ∈ s) :
    IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  have := nhdsWithin_neBot_of_mem hx
  isCoboundedUnder_le_of_eventually_le _
    ((eventually_prod_nhdsWithin_of_forall_mem h x).mono fun _ hp ↦ (abs_le.1 hp).1)

/-- A uniform bound on `s` for the absolute values passes to the upper half-relaxed limit. -/
theorem abs_upperRelaxedLimit_le (hx : x ∈ s) : |upperRelaxedLimit l u s x| ≤ C :=
  abs_le.2 ⟨le_upperRelaxedLimit hx (isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le h x)
      (h.mono fun _ hi y hy ↦ (abs_le.1 (hi y hy)).1),
    upperRelaxedLimit_le (isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le h hx)
      (h.mono fun _ hi y hy ↦ (abs_le.1 (hi y hy)).2)⟩

/-- A uniform bound on `s` for the absolute values passes to the lower half-relaxed limit. -/
theorem abs_lowerRelaxedLimit_le (hx : x ∈ s) : |lowerRelaxedLimit l u s x| ≤ C := by
  rw [← abs_neg, ← upperRelaxedLimit_neg]
  exact abs_upperRelaxedLimit_le (by simpa only [abs_neg] using h) hx

end Bounded

/-- The upper half-relaxed limit of a uniformly bounded family is upper semicontinuous on `s`. -/
theorem upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) : UpperSemicontinuousOn (upperRelaxedLimit l u s) s := by
  rcases l.eq_or_neBot with rfl | hl
  · -- Along the trivial filter the limit is a constant.
    have heq : upperRelaxedLimit ⊥ u s = fun _ ↦ limsup (fun p : ι × X ↦ u p.1 p.2) ⊥ :=
      funext fun x ↦ by rw [upperRelaxedLimit_def, bot_prod]
    exact heq ▸ upperSemicontinuousOn_const
  · exact upperSemicontinuousOn_upperRelaxedLimit
      (fun x _ ↦ isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le h x)
      fun _ hx ↦ isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le h hx

/-- The lower half-relaxed limit of a uniformly bounded family is lower semicontinuous on `s`. -/
theorem lowerSemicontinuousOn_lowerRelaxedLimit_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) : LowerSemicontinuousOn (lowerRelaxedLimit l u s) s := by
  have hneg := upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le (l := l) (s := s) (C := C)
    (u := fun i y ↦ -u i y) (by simpa only [abs_neg] using h)
  have heq : lowerRelaxedLimit l u s = -upperRelaxedLimit l (fun i y ↦ -u i y) s := by
    ext x
    rw [Pi.neg_apply, upperRelaxedLimit_neg, neg_neg]
  exact heq ▸ hneg.neg

/-- **One-sided uniform estimate**: if the upper half-relaxed limit of `u` is less than `g` on a
compact set `t ⊆ s`, for a function `g` that is lower semicontinuous within `s` at the points of
`t`, then for some `δ > 0`, eventually along `l`, `u i + δ < g` on `t`. -/
theorem _root_.IsCompact.exists_pos_eventually_add_lt {t : Set X} (ht : IsCompact t) (hts : t ⊆ s)
    {g : X → ℝ} (hg : ∀ x ∈ t, LowerSemicontinuousWithinAt g s x)
    (hb : ∀ x ∈ t, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hlt : ∀ x ∈ t, upperRelaxedLimit l u s x < g x) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ t, u i x + δ < g x := by
  -- The estimate holds near each point of `t` for `(δ, i)` in a set of the filter `𝓝 0 ×ˢ l`.
  have hloc : ∀ x ∈ t, {q : (ℝ × ι) × X | q.2 ∈ s → u q.1.2 q.2 + q.1.1 < g q.2} ∈
      (𝓝 0 ×ˢ l) ×ˢ 𝓝 x := by
    intro x hx
    obtain ⟨a, hxa, hag⟩ := exists_between (hlt x hx)
    obtain ⟨b, hab, hbg⟩ := exists_between hag
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (eventually_lt_of_limsup_lt hxa (hb x hx))
    filter_upwards [((eventually_lt_nhds (sub_pos.2 hab)).prod_mk hp).prod_mk
      (eventually_nhdsWithin_iff.1 (hq.and (hg x hx b hbg)))] with z hz hzs
    have := hpq hz.1.2 (hz.2 hzs).1
    linarith [hz.1.1, (hz.2 hzs).2]
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ) ×ˢ l, ∀ x ∈ t, u q.2 x + q.1 < g x :=
    (Eventually.curry (ht.mem_prod_nhdsSet_of_forall hloc)).mono
      fun _ h x hx ↦ h.self_of_nhdsSet x hx (hts hx)
  obtain ⟨δ, hδ, hpos⟩ :=
    ((hev.curry.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hpos, hδ⟩

end Real

end TauCeti
