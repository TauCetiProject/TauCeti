/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Semicontinuity.Envelope
import TauCeti.Topology.ContinuousOn.NhdsWithin

/-!
# Half-relaxed limits

Let `u i : X → β` be a family of functions indexed by a type with a filter `l`, and `s ⊆ X`. The
*upper half-relaxed limit* of `u` along `l`, relative to `s`, is
`ū(x) = limsup_{i → l, y → x, y ∈ s} u i y`, and the *lower half-relaxed limit* is the
corresponding `liminf`. They were introduced by Barles and Perthame to pass to the limit in
viscosity solutions without compactness. For real functions, a uniform bound suffices for upper
and lower semicontinuity on `closure s`, respectively. For a nontrivial `l` the lower limit is
then at most the upper one there. For a constant family and nontrivial `l` the limits are the
semicontinuous envelopes `Set.upperEnvelope` and `Set.lowerEnvelope`.

If `ū < g` on a compact set `t`, `g` is lower semicontinuous on `t` and the family is bounded
above along `l ×ˢ 𝓝[s] x` at each `x ∈ t`, then eventually `u i + δ < g` on `t ∩ s`
for some `δ > 0`. The dual estimate holds for the lower limit.

## Main definitions

* `Filter.upperRelaxedLimit l u s`, `Filter.lowerRelaxedLimit l u s`: the half-relaxed limits.

## Main statements

* `TauCeti.upperSemicontinuousOn_upperRelaxedLimit` and
  `TauCeti.lowerSemicontinuousOn_lowerRelaxedLimit`: semicontinuity wherever the required
  bounds hold.
* `Filter.IsCoboundedUnder.upperRelaxedLimit_le`, `TauCeti.le_upperRelaxedLimit`, and their duals:
  a uniform bound passes to the half-relaxed limits.
* `TauCeti.lowerRelaxedLimit_le_upperRelaxedLimit`: comparison on `closure s`.
* `Filter.upperRelaxedLimit_neg`, `Filter.lowerRelaxedLimit_neg`: duality, for real functions.
* `Filter.Eventually.abs_upperRelaxedLimit_le`,
  `Filter.Eventually.upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le` and their duals:
  bounds and semicontinuity for uniformly bounded real families.
* `IsCompact.exists_pos_eventually_add_lt` and
  `IsCompact.exists_pos_eventually_add_lt_of_lt_lowerRelaxedLimit` give uniform estimates on
  compact sets.
* `ContinuousOn.frequently_exists_approx_max_of_upperRelaxedLimit` and its dual select
  approximate extrema near a strict contact point.

## References

* G. Barles and B. Perthame, *Discontinuous solutions of deterministic optimal stopping time
  problems*, RAIRO Modél. Math. Anal. Numér. 21 (1987), 557–579.
* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §6.
-/

public section

open Filter Set
open scoped Topology

namespace Filter

open Eventually IsCoboundedUnder

section Lattice

variable {ι X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLattice β] {l : Filter ι}
  {u : ι → X → β} {s : Set X} {x : X} {c : β}

/-- The **upper half-relaxed limit** `limsup_{i → l, y → x, y ∈ s} u i y` of the family `u` along
`l`, relative to `s`. Assume `l ×ˢ 𝓝[s] x` is nontrivial and `u` bounded along it. -/
@[to_dual lowerRelaxedLimit
  /-- The **lower half-relaxed limit** `liminf_{i → l, y → x, y ∈ s} u i y` of the family
`u` along `l`, relative to `s`. Assume `l ×ˢ 𝓝[s] x` is nontrivial and `u` bounded along it. -/]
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

/-- Families that eventually agree on `s` have the same upper half-relaxed limit relative to `s`. -/
@[to_dual Eventually.lowerRelaxedLimit_congr
  /-- Families that eventually agree on `s` have the same lower half-relaxed limit relative to
  `s`. -/]
theorem Eventually.upperRelaxedLimit_congr {v : ι → X → β}
    (h : ∀ᶠ i in l, EqOn (u i) (v i) s) : upperRelaxedLimit l u s = upperRelaxedLimit l v s := by
  funext x
  exact limsup_congr (eventually_prod_nhdsWithin_of_forall_mem
    (h.mono fun _ hi _ hy ↦ hi hy) x)

/-- Eventual comparison on `s` passes to upper half-relaxed limits where the smaller family
is cobounded above and the larger one is bounded above along the product filter. -/
@[to_dual Eventually.lowerRelaxedLimit_mono
  /-- Eventual comparison on `s` passes to lower half-relaxed limits where the larger family
  is cobounded below and the smaller one is bounded below along the product filter. -/]
theorem Eventually.upperRelaxedLimit_mono {v : ι → X → β}
    (h : ∀ᶠ i in l, ∀ y ∈ s, u i y ≤ v i y)
    (hu : IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hv : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ v p.1 p.2) :
    upperRelaxedLimit l u s x ≤ upperRelaxedLimit l v s x :=
  limsup_le_limsup (eventually_prod_nhdsWithin_of_forall_mem h x) hu hv

/-- An upper bound `c` for `u i` on `s`, eventually along `l`, is an upper bound for the upper
half-relaxed limit, where `u` is cobounded above. -/
@[to_dual IsCoboundedUnder.le_lowerRelaxedLimit
  /-- A lower bound `c` for `u i` on `s`, eventually along `l`, is a lower bound for the lower
  half-relaxed limit, where `u` is cobounded below. -/]
theorem IsCoboundedUnder.upperRelaxedLimit_le
    (hb : IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (h : ∀ᶠ i in l, ∀ y ∈ s, u i y ≤ c) : upperRelaxedLimit l u s x ≤ c :=
  limsup_le_of_le hb (eventually_prod_nhdsWithin_of_forall_mem h x)

/-- On `closure s`, a lower bound `c` for `u i` on `s`, eventually along `l`, is a lower bound for
the upper half-relaxed limit, where `u` is bounded above. -/
@[to_dual _root_.TauCeti.lowerRelaxedLimit_le
  /-- On `closure s`, an upper bound `c` for `u i` on `s`, eventually along `l`, is an upper bound
  for the lower half-relaxed limit, where `u` is bounded below. -/]
theorem _root_.TauCeti.le_upperRelaxedLimit [l.NeBot] (hx : x ∈ closure s)
    (hb : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (h : ∀ᶠ i in l, ∀ y ∈ s, c ≤ u i y) : c ≤ upperRelaxedLimit l u s x :=
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  le_limsup_of_frequently_le (eventually_prod_nhdsWithin_of_forall_mem h x).frequently hb

/-- On `closure s` where `u` is bounded, the lower half-relaxed limit is at most the upper one. -/
theorem _root_.TauCeti.lowerRelaxedLimit_le_upperRelaxedLimit [l.NeBot] (hx : x ∈ closure s)
    (hle : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hge : IsBoundedUnder (· ≥ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2) :
    lowerRelaxedLimit l u s x ≤ upperRelaxedLimit l u s x :=
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  liminf_le_limsup hle hge

end Lattice

section LinearOrder

variable {ι X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder β] {l : Filter ι}
  {u : ι → X → β} {s : Set X}

/-- The upper half-relaxed limit is upper semicontinuous on `t` if `u` is bounded above and
cobounded above along `l ×ˢ 𝓝[s] x` at each `x ∈ t`. -/
@[to_dual _root_.TauCeti.lowerSemicontinuousOn_lowerRelaxedLimit
  /-- The lower half-relaxed limit is lower semicontinuous on `t` if `u` is bounded below and
  cobounded below along `l ×ˢ 𝓝[s] x` at each `x ∈ t`. -/]
theorem _root_.TauCeti.upperSemicontinuousOn_upperRelaxedLimit {t : Set X}
    (hb : ∀ x ∈ t, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hc : ∀ x ∈ t, IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2) :
    UpperSemicontinuousOn (upperRelaxedLimit l u s) t := by
  intro x hx c hxc
  obtain ⟨d, hd, e, hec, hsep⟩ := hxc.exists_disjoint_Iio_Ioi
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    eventually_prod_iff.1 (eventually_lt_of_limsup_lt (hd : _ < d) (hb x hx))
  filter_upwards [(eventually_nhds_nhdsWithin.2 hq).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hyt
  refine (limsup_le_of_le (hc y hyt) ((hp.prod_mk hy).mono fun z hz ↦ ?_)).trans_lt hec
  exact le_of_forall_gt (hsep _ (hpq hz.1 hz.2))

end LinearOrder

/-! ### Real functions -/

section Real

open TauCeti

variable {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {u : ι → X → ℝ} {s : Set X}

/-- The upper half-relaxed limit of `-u` is the negative of the lower one of `u`. -/
@[simp] theorem upperRelaxedLimit_neg (l : Filter ι) (u : ι → X → ℝ) (s : Set X) (x : X) :
    upperRelaxedLimit l (fun i y ↦ -u i y) s x = -lowerRelaxedLimit l u s x := by
  rw [upperRelaxedLimit_def, lowerRelaxedLimit_def, limsup_eq, liminf_eq, ← Real.sInf_neg]
  congr 1 with a
  simp only [mem_ofPred_eq, Set.mem_neg, neg_le]

/-- The lower half-relaxed limit of `-u` is the negative of the upper one of `u`. -/
@[simp] theorem lowerRelaxedLimit_neg (l : Filter ι) (u : ι → X → ℝ) (s : Set X) (x : X) :
    lowerRelaxedLimit l (fun i y ↦ -u i y) s x = -upperRelaxedLimit l u s x := by
  simpa only [neg_neg] using
    (congrArg Neg.neg (upperRelaxedLimit_neg l (fun i y ↦ -u i y) s x)).symm

namespace Eventually

/-- A family that is uniformly bounded on `s`, eventually along `l`, is bounded above along the
filters of the half-relaxed limits. -/
theorem isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) (x : X) :
    IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  isBoundedUnder_of_eventually_le
    ((eventually_prod_nhdsWithin_of_forall_mem h x).mono fun _ hp ↦ (abs_le.1 hp).2)

/-- A family that is uniformly bounded on `s`, eventually along `l`, is bounded below along the
filters of the half-relaxed limits. -/
theorem isBoundedUnder_ge_prod_nhdsWithin_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) (x : X) :
    IsBoundedUnder (· ≥ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  isBoundedUnder_of_eventually_ge
    ((eventually_prod_nhdsWithin_of_forall_mem h x).mono fun _ hp ↦ (abs_le.1 hp).1)

section Bounded

variable [l.NeBot] {C : ℝ} (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) {x : X}
include h

/-- A family that is uniformly bounded on `s`, eventually along `l`, is cobounded above along the
filters of the half-relaxed limits on `closure s`. -/
theorem isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le (hx : x ∈ closure s) :
    IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  (isBoundedUnder_ge_prod_nhdsWithin_of_forall_abs_le h x).isCoboundedUnder_le

/-- An eventual uniform absolute bound gives coboundedness below along the filters of the
half-relaxed limits on `closure s` for nontrivial `l`. -/
theorem isCoboundedUnder_ge_prod_nhdsWithin_of_forall_abs_le (hx : x ∈ closure s) :
    IsCoboundedUnder (· ≥ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2 :=
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  (isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le h x).isCoboundedUnder_ge

/-- A uniform bound on `s` for the absolute values passes to the upper half-relaxed limit. -/
theorem abs_upperRelaxedLimit_le (hx : x ∈ closure s) : |upperRelaxedLimit l u s x| ≤ C :=
  abs_le.2 ⟨le_upperRelaxedLimit hx (isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le h x)
      (h.mono fun _ hi y hy ↦ (abs_le.1 (hi y hy)).1),
    upperRelaxedLimit_le (isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le h hx)
      (h.mono fun _ hi y hy ↦ (abs_le.1 (hi y hy)).2)⟩

/-- A uniform bound on `s` for the absolute values passes to the lower half-relaxed limit. -/
theorem abs_lowerRelaxedLimit_le (hx : x ∈ closure s) : |lowerRelaxedLimit l u s x| ≤ C := by
  rw [← abs_neg, ← upperRelaxedLimit_neg]
  exact abs_upperRelaxedLimit_le (by simpa only [abs_neg] using h) hx

end Bounded

/-- The upper half-relaxed limit of a uniformly bounded family is upper semicontinuous
on `closure s`. -/
theorem upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) :
    UpperSemicontinuousOn (upperRelaxedLimit l u s) (closure s) := by
  rcases l.eq_or_neBot with rfl | hl
  · -- Along the trivial filter the limit is a constant.
    have heq : upperRelaxedLimit ⊥ u s = fun _ ↦ limsup (fun p : ι × X ↦ u p.1 p.2) ⊥ :=
      funext fun x ↦ by rw [upperRelaxedLimit_def, bot_prod]
    exact heq ▸ upperSemicontinuousOn_const
  · exact upperSemicontinuousOn_upperRelaxedLimit
      (fun x _ ↦ isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le h x)
      fun _ hx ↦ isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le h hx

/-- The lower half-relaxed limit of a uniformly bounded family is lower semicontinuous
on `closure s`. -/
theorem lowerSemicontinuousOn_lowerRelaxedLimit_of_forall_abs_le {C : ℝ}
    (h : ∀ᶠ i in l, ∀ y ∈ s, |u i y| ≤ C) :
    LowerSemicontinuousOn (lowerRelaxedLimit l u s) (closure s) := by
  have hneg := upperSemicontinuousOn_upperRelaxedLimit_of_forall_abs_le (l := l) (s := s) (C := C)
    (u := fun i y ↦ -u i y) (by simpa only [abs_neg] using h)
  have heq : lowerRelaxedLimit l u s = -upperRelaxedLimit l (fun i y ↦ -u i y) s := by
    ext x
    rw [Pi.neg_apply, upperRelaxedLimit_neg, neg_neg]
  exact heq ▸ hneg.neg

end Eventually

/-- If the upper half-relaxed limit is below a lower semicontinuous function `g` on a compact
set `t` and `u` is bounded above along `l ×ˢ 𝓝[s] x` at each `x ∈ t`, then eventually
`u i + δ < g` on `t ∩ s` for some `δ > 0`. -/
theorem _root_.IsCompact.exists_pos_eventually_add_lt {t : Set X} (ht : IsCompact t)
    {g : X → ℝ} (hg : LowerSemicontinuousOn g t)
    (hb : ∀ x ∈ t, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hlt : ∀ x ∈ t, upperRelaxedLimit l u s x < g x) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ t ∩ s, u i x + δ < g x := by
  -- The estimate holds near each point of `t` for `(δ, i)` in a set of the filter `𝓝 0 ×ˢ l`.
  have hloc : ∀ x ∈ t, {q : (ℝ × ι) × X | q.2 ∈ t ∩ s → u q.1.2 q.2 + q.1.1 < g q.2} ∈
      (𝓝 0 ×ˢ l) ×ˢ 𝓝 x := by
    intro x hx
    obtain ⟨a, hxa, hag⟩ := exists_between (hlt x hx)
    obtain ⟨b, hab, hbg⟩ := exists_between hag
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (eventually_lt_of_limsup_lt hxa (hb x hx))
    have hqt := hq.filter_mono (nhdsWithin_mono x (s := t ∩ s) inter_subset_right)
    have hgt := (hg x hx b hbg).filter_mono (nhdsWithin_mono x (s := t ∩ s) inter_subset_left)
    filter_upwards [((eventually_lt_nhds (sub_pos.2 hab)).prod_mk hp).prod_mk
      (eventually_nhdsWithin_iff.1 (hqt.and hgt))] with z hz hzs
    have := hpq hz.1.2 (hz.2 hzs).1
    linarith [hz.1.1, (hz.2 hzs).2]
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ) ×ˢ l, ∀ x ∈ t ∩ s, u q.2 x + q.1 < g x :=
    (Eventually.curry (ht.mem_prod_nhdsSet_of_forall hloc)).mono
      fun _ h x hx ↦ h.self_of_nhdsSet x hx.1 hx
  obtain ⟨δ, hδ, hpos⟩ :=
    ((hev.curry.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hpos, hδ⟩

/-- If an upper semicontinuous function `g` lies below the lower half-relaxed limit on a compact
set `t` and `u` is bounded below along `l ×ˢ 𝓝[s] x` at each `x ∈ t`, then eventually
`g + δ < u i` on `t ∩ s` for some `δ > 0`. -/
theorem _root_.IsCompact.exists_pos_eventually_add_lt_of_lt_lowerRelaxedLimit
    {t : Set X} (ht : IsCompact t) {g : X → ℝ} (hg : UpperSemicontinuousOn g t)
    (hb : ∀ x ∈ t, IsBoundedUnder (· ≥ ·) (l ×ˢ 𝓝[s] x) fun p ↦ u p.1 p.2)
    (hlt : ∀ x ∈ t, g x < lowerRelaxedLimit l u s x) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ x ∈ t ∩ s, g x + δ < u i x := by
  obtain ⟨δ, hδ, he⟩ := ht.exists_pos_eventually_add_lt hg.neg (l := l)
    (u := fun i y ↦ -u i y) (fun x hx ↦ isBoundedUnder_le_neg.mpr (hb x hx))
    (fun x hx ↦ by simpa using hlt x hx)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [he] with i hi x hx
  have := hi x hx
  rw [Pi.neg_apply] at this
  linarith

/-- Suppose `|w i| ≤ C` on `K` eventually along a nontrivial filter `l`. Let `ψ` be continuous on
`K ∪ t` for compact `t`, equal the upper half-relaxed limit at `x₀ ∈ K`, lie strictly above it
elsewhere on `t`, and satisfy `C + 1 ≤ ψ` on `K ∖ t`. Frequently the supremum of `w i - ψ` on `K`
is small and can be approximated in any prescribed relative neighbourhood of `x₀`. -/
theorem _root_.ContinuousOn.frequently_exists_approx_max_of_upperRelaxedLimit
    {K t : Set X} {C : ℝ} {w : ι → X → ℝ} {ψ : X → ℝ}
    (hψ : ContinuousOn ψ (K ∪ t))
    {x₀ : X} (hx₀ : x₀ ∈ K)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C) [l.NeBot]
    (hψx : ψ x₀ = upperRelaxedLimit l w K x₀) (ht : IsCompact t)
    (hψt : ∀ x ∈ K \ t, C + 1 ≤ ψ x)
    (hψlt : ∀ x ∈ t, x ≠ x₀ → upperRelaxedLimit l w K x < ψ x) {O : Set X}
    (hO : O ∈ 𝓝[K] x₀) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ i in l, ∃ ξ, |ξ| < η ∧ (∀ x ∈ K, w i x ≤ ψ x + ξ) ∧
      ∀ δ > 0, ∃ x ∈ K ∩ O, |ψ x + ξ - w i x| < δ := by
  have hbdd (x : X) := isBoundedUnder_le_prod_nhdsWithin_of_forall_abs_le hbound x
  obtain ⟨U, hU, hxU, hUO⟩ := mem_nhdsWithin.mp hO
  have hψc : ContinuousOn ψ t := hψ.mono subset_union_right
  -- Off `U` the family stays below `ψ` by a fixed amount, and on `t ∩ K` it is at most `ψ + η / 2`.
  obtain ⟨δ, hδ, hoff⟩ := (ht.diff hU).exists_pos_eventually_add_lt
    (hψc.mono sdiff_subset).lowerSemicontinuousOn (fun x _ ↦ hbdd x)
    fun x hx ↦ hψlt x hx.1 fun h ↦ hx.2 (h ▸ hxU)
  have hψη : ∀ x ∈ t, upperRelaxedLimit l w K x < ψ x + η / 2 := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · linarith
    · linarith [hψlt x hx hne]
  obtain ⟨δ', hδ', hon⟩ := ht.exists_pos_eventually_add_lt (g := fun x ↦ ψ x + η / 2)
    (hψc.add continuousOn_const).lowerSemicontinuousOn (fun x _ ↦ hbdd x) hψη
  set ε := min η (min δ 1)
  have hε0 : 0 < ε := by positivity
  have hfreq : ∃ᶠ p in l ×ˢ 𝓝[K] x₀, ψ x₀ - ε / 2 < w p.1 p.2 := by
    refine frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_prod_nhdsWithin_of_forall_abs_le hbound (subset_closure hx₀)) ?_
    rw [← upperRelaxedLimit_def, ← hψx]
    linarith
  have hψnear : ∀ᶠ x in 𝓝[K] x₀, x ∈ K ∧ ψ x < ψ x₀ + ε / 2 :=
    eventually_mem_nhdsWithin.and
      ((hψ.mono subset_union_left x₀ hx₀).tendsto.eventually_lt_const (by linarith))
  refine tendsto_fst.frequently
    ((hfreq.and_eventually ((hbound.and (hoff.and hon)).prod_mk hψnear)).mono ?_)
  rintro ⟨i, z⟩ ⟨hz, ⟨hi, hioff, hion⟩, hzK, hzψ⟩
  set D : Set ℝ := (fun x ↦ w i x - ψ x) '' K
  have hfar {x : X} (hx : x ∈ K \ t) : w i x - ψ x ≤ -1 := by
    linarith [hψt x hx, (abs_le.1 (hi x hx.1)).2]
  have hub : ∀ a ∈ D, a ≤ η / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxt : x ∈ t
    · linarith [hion x ⟨hxt, hx⟩]
    · linarith [hfar ⟨hx, hxt⟩]
  have hle {x : X} (hx : x ∈ K) : w i x - ψ x ≤ sSup D :=
    le_csSup ⟨_, hub⟩ (mem_image_of_mem _ hx)
  have hlow : -ε < sSup D := by linarith [hle hzK]
  have hne : D.Nonempty := ⟨_, mem_image_of_mem _ hzK⟩
  refine ⟨sSup D, abs_lt.2 ⟨by linarith [min_le_left η (min δ 1)], ?_⟩,
    fun x hx ↦ by linarith [hle hx], fun δ₀ hδ₀ ↦ ?_⟩
  · linarith [csSup_le hne hub]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne (max_lt (sub_lt_self _ hδ₀) hlow)
  obtain ⟨hx₁, hx₂⟩ := max_lt_iff.1 hxlt
  have hε₂ : ε ≤ min δ 1 := min_le_right _ _
  refine ⟨x, ⟨hx, by_contra fun hxO ↦ ?_⟩, abs_lt.2 ⟨by linarith [hle hx], by linarith⟩⟩
  by_cases hxt : x ∈ t
  · linarith [hioff x ⟨⟨hxt, fun hu ↦ hxO (hUO ⟨hu, hx⟩)⟩, hx⟩, min_le_left δ 1]
  · linarith [hfar ⟨hx, hxt⟩, min_le_right δ 1]

/-- Suppose `|w i| ≤ C` on `K` eventually along a nontrivial filter `l`. Let `ψ` be continuous on
`K ∪ t` for compact `t`, equal the lower half-relaxed limit at `x₀ ∈ K`, lie strictly below it
elsewhere on `t`, and satisfy `ψ ≤ -(C + 1)` on `K ∖ t`. Frequently the infimum of `w i - ψ` on `K`
is small in absolute value and can be approximated in any relative neighbourhood of `x₀`. -/
theorem _root_.ContinuousOn.frequently_exists_approx_min_of_lowerRelaxedLimit
    {K t : Set X} {C : ℝ} {w : ι → X → ℝ} {ψ : X → ℝ}
    (hψ : ContinuousOn ψ (K ∪ t))
    {x₀ : X} (hx₀ : x₀ ∈ K)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C) [l.NeBot]
    (hψx : ψ x₀ = lowerRelaxedLimit l w K x₀) (ht : IsCompact t)
    (hψt : ∀ x ∈ K \ t, ψ x ≤ -(C + 1))
    (hψlt : ∀ x ∈ t, x ≠ x₀ → ψ x < lowerRelaxedLimit l w K x) {O : Set X}
    (hO : O ∈ 𝓝[K] x₀) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ i in l, ∃ ξ, |ξ| < η ∧ (∀ x ∈ K, ψ x + ξ ≤ w i x) ∧
      ∀ δ > 0, ∃ x ∈ K ∩ O, |ψ x + ξ - w i x| < δ := by
  refine (hψ.neg.frequently_exists_approx_max_of_upperRelaxedLimit (w := fun i y ↦ -w i y)
    (C := C) hx₀ (by simpa only [abs_neg] using hbound) (by simp [hψx]) ht
    (fun x hx ↦ by simpa using neg_le_neg (hψt x hx))
    (fun x hx hne ↦ by simpa using hψlt x hx hne) hO hη).mono ?_
  rintro i ⟨ξ, hξ, hle, happ⟩
  refine ⟨-ξ, by rwa [abs_neg], fun x hx ↦ ?_, fun δ hδ ↦ ?_⟩
  · have := hle x hx
    rw [Pi.neg_apply] at this
    linarith
  obtain ⟨x, hx, he⟩ := happ δ hδ
  refine ⟨x, hx, ?_⟩
  rw [Pi.neg_apply, abs_lt] at he
  exact abs_lt.mpr ⟨by linarith [he.2], by linarith [he.1]⟩

end Real

end Filter
