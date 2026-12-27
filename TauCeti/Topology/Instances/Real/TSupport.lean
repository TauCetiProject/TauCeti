/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Support
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Topology.Algebra.Support

/-!
# Supports inside an open interval and a strip

A function on `ℝ` whose topological support is contained in `(0, R)` has its support inside
`(0, R')` for some `R' < R`: the support is closed and the interval is a ball in a proper space.

Precomposing with a dilation `x ↦ r x` preserves compact support and keeps `0` outside the
topological support.

A function on a strip `ℝ × X` vanishing whenever the first coordinate lies outside `(a, b)` has
its topological support in the closed strip `[a, b] × X`, so it vanishes near every point outside
that strip. A function on `T × (ℝ × Y)` supported where the outer coordinates lie in closed sets
`A` and `B` has every point of its topological support translated by an integer in the middle
coordinate into `A × [0, 1] × B`, one period of the support. Conversely, a function with compact
support in the image of a half-strip `(R, ∞) × X`, along which a continuous function grows strictly
with the first coordinate, vanishes on the half-strip beyond some `b`.

A function whose positive closed support `tsupport f ∩ Ioi 0` is compact has that support inside
an interval `[a, b]` with `0 < a`, and conversely; moreover the reflection `y ↦ f y⁻¹` again has
compact positive closed support. Such a function vanishes eventually at `∞` and on a right
neighbourhood of `0`.

## Main results

* `ContinuousOn.pos_of_tsupport_subset_Icc_mul_exp_of_ne_zero`: a nonzero function continuous on
  `(0, ∞)` with closed support in `[b, b exp a]`, `b > 0`, forces `a > 0`.
* `TauCeti.exists_lt_tsupport_subset_Ioo`: the support shrinks to `(0, R')` with `R' < R`.
* `TauCeti.zero_notMem_tsupport_comp_mul_left`, `HasCompactSupport.comp_mul_left`: precomposing
  with a dilation `x ↦ r x` keeps `0` outside the topological support and preserves compact support
  of a function vanishing at `0`.
* `TauCeti.eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc`: a function on `ℝ × X`
  vanishing for `s ∉ (a, b)` vanishes near every point whose first coordinate is outside `[a, b]`.
* `TauCeti.exists_add_zsmul_mem_of_mem_tsupport`: a point of the topological support of a function
  on `T × (ℝ × Y)` supported in `A × ℝ × B`, for closed `A` and `B`, is moved by an integer
  translation of the middle coordinate into `A × [0, 1] × B`.
* `HasCompactSupport.exists_forall_notMem_Ioo_comp_eq_zero`: a function with compact support in
  the image `ψ ((R, ∞) × X)` of a map along which a continuous function grows strictly with the
  first coordinate vanishes along `ψ` outside a band `(R, b) × X`.
* `IsCompact.exists_pos_tsupport_inter_Ioi_subset_Icc`: a compact positive closed support lies in
  some `[a, b]` with `0 < a`.
* `TauCeti.isCompact_tsupport_inter_Ioi_of_support_inter_Ioi_subset_Icc`: conversely, a function
  vanishing on `(0, ∞)` off some `[a, b]` with `0 < a` has compact positive closed support.
* `IsCompact.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi`,
  `IsCompact.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi`: such a function vanishes
  eventually at `∞` and on a right neighbourhood of `0`.
* `IsCompact.tsupport_comp_inv_inter_Ioi`: reflecting by `y ↦ y⁻¹` preserves compactness
  of the positive closed support.
-/

public section

namespace TauCeti

open Metric Set
open scoped Topology

variable {R : ℝ} {F : Type*} [Zero F]

/-- A nonzero function continuous on `(0, ∞)`, with values in a T₁ space and closed support in
`[b, b exp a]` with `b > 0`, has `a > 0`. -/
theorem _root_.ContinuousOn.pos_of_tsupport_subset_Icc_mul_exp_of_ne_zero [TopologicalSpace F]
    [T1Space F] {g : ℝ → F} {a b : ℝ} (hg : ContinuousOn g (Ioi 0)) (hb : 0 < b)
    (hs : tsupport g ⊆ Icc b (b * Real.exp a)) (hne : g ≠ 0) : 0 < a := by
  have hcont := hg.continuous_of_tsupport_subset isOpen_Ioi (fun _ ht ↦ hb.trans_le (hs ht).1)
  exact Real.one_lt_exp_iff.mp ((lt_mul_iff_one_lt_right hb).mp
    (hcont.lt_of_support_subset_Icc_of_ne_zero ((subset_tsupport g).trans hs) hne))

/-- A test function `ψ` supported in `(0, R)` is supported in some `(0, R')` with `R' < R`. -/
lemma exists_lt_tsupport_subset_Ioo (hR : 0 < R) {ψ : ℝ → F}
    (hψs : tsupport ψ ⊆ Ioo 0 R) : ∃ R', 0 < R' ∧ R' < R ∧ tsupport ψ ⊆ Ioo 0 R' := by
  have hball : Ioo (0 : ℝ) R = ball (R / 2) (R / 2) := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> ring
  obtain ⟨r, hr, hψr⟩ :=
    exists_pos_lt_subset_ball (half_pos hR) (isClosed_tsupport ψ) (hball ▸ hψs)
  rw [Real.ball_eq_Ioo] at hψr
  exact ⟨R / 2 + r, by linarith [hr.1], by linarith [hr.2],
    hψr.trans (Ioo_subset_Ioo (by linarith [hr.2]) le_rfl)⟩

/-- Precomposing with a dilation `x ↦ r x` keeps `0` outside the topological support. -/
theorem zero_notMem_tsupport_comp_mul_left {f : ℝ → F} (hf0 : (0 : ℝ) ∉ tsupport f) (r : ℝ) :
    (0 : ℝ) ∉ tsupport fun x ↦ f (r * x) := fun h ↦ hf0 <| by
  simpa only [Set.mem_preimage, mul_zero] using
    tsupport_comp_subset_preimage (f := fun x : ℝ ↦ r * x) f (by fun_prop) h

/-- Precomposing with a dilation `x ↦ r x` preserves compact support of a function vanishing at
`0` (for `r = 0` the composite is the constant `f 0 = 0`). -/
theorem _root_.HasCompactSupport.comp_mul_left {f : ℝ → F} (hfc : HasCompactSupport f)
    (hf0 : f 0 = 0) (r : ℝ) : HasCompactSupport fun x ↦ f (r * x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [zero_mul, hf0]
    exact HasCompactSupport.zero
  · simpa only [smul_eq_mul] using hfc.comp_smul hr

/-- A function on `ℝ × X` vanishing for `s ∉ (a, b)` vanishes near every point with `s ∉ [a, b]`,
outside the closed strip `[a, b] × X` containing its support. -/
theorem eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc {X : Type*} [TopologicalSpace X]
    {f : ℝ × X → F} {a b : ℝ} (hf : ∀ s x, s ∉ Ioo a b → f (s, x) = 0) {z : ℝ × X}
    (hz : z.1 ∉ Icc a b) : f =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz <|
    closure_minimal (t := Prod.fst ⁻¹' Icc a b) (Function.support_subset_iff'.2 fun w hw ↦
      hf w.1 w.2 fun h ↦ hw (Ioo_subset_Icc_self h)) (isClosed_Icc.preimage continuous_fst) h

/-- Let `f` be a function on `T × (ℝ × Y)` whose support lies in `A × ℝ × B` for closed sets `A`
and `B`. Then every point of its topological support is moved by an integer translation of the
middle coordinate into `A × [0, 1] × B`, one period of the support. For a function periodic in the
middle coordinate this is the support hypothesis of
`Function.Periodic.exists_lipschitzWith_of_isCompact`. -/
theorem exists_add_zsmul_mem_of_mem_tsupport {T Y : Type*} [TopologicalSpace T] [AddGroup T]
    [TopologicalSpace Y] [AddGroup Y] {f : T × (ℝ × Y) → F} {A : Set T} {B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hf : Function.support f ⊆ A ×ˢ (univ ×ˢ B))
    {q : T × (ℝ × Y)} (hq : q ∈ tsupport f) :
    ∃ m : ℤ, q + m • ((0 : T), ((1 : ℝ), (0 : Y))) ∈ A ×ˢ (Icc (0 : ℝ) 1 ×ˢ B) := by
  obtain ⟨h₁, -, h₂⟩ := closure_minimal hf (hA.prod (isClosed_univ.prod hB)) hq
  refine ⟨-⌊q.2.1⌋, by simpa using h₁, ?_, by simpa using h₂⟩
  simpa using fst_add_neg_floor_mem q.2

/-- Let a continuous function `g` read along a map `ψ : ℝ × X → Y` as a strictly increasing
function `h` of the first coordinate. A function with compact support in `ψ ((R, ∞) × X)`, on whose
support `g` stays below some value of `h`, vanishes along `ψ` for first coordinates outside an
interval `(R, b)`. -/
theorem _root_.HasCompactSupport.exists_forall_notMem_Ioo_comp_eq_zero {X Y : Type*}
    [TopologicalSpace Y] {ψ : ℝ × X → Y} {g : Y → ℝ} (hg : Continuous g) {h : ℝ → ℝ}
    (hh : StrictMono h) (hgψ : ∀ s x, g (ψ (s, x)) = h s) {f : Y → F} (hf : HasCompactSupport f)
    {R : ℝ} (hfR : tsupport f ⊆ ψ '' (Ioi R ×ˢ univ)) (hlt : ∀ y ∈ tsupport f, ∃ s, g y < h s) :
    ∃ b, ∀ s x, s ∉ Ioo R b → f (ψ (s, x)) = 0 := by
  rcases (tsupport f).eq_empty_or_nonempty with he | hne
  · exact ⟨R, fun s x _ ↦ image_eq_zero_of_notMem_tsupport (by simp [he])⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hf.isCompact.exists_isMaxOn hne hg.continuousOn
  obtain ⟨b, hb⟩ := hlt y₀ hy₀
  refine ⟨b, fun s x hs ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  rcases le_or_gt s R with hsR | hsR
  · -- The point `ψ (s, x)` is also `ψ (s', x')` with `s' > R`, and `g` tells `s = s'`.
    obtain ⟨⟨s', x'⟩, ⟨hs', -⟩, heq⟩ := hfR hmem
    have h' := hgψ s' x'
    rw [heq, hgψ s x] at h'
    exact (not_lt.2 hsR) (hh.injective h' ▸ hs')
  · -- Beyond `b`, the value `h s` exceeds the maximum of `g` on the support.
    have hbs : b ≤ s := not_lt.1 fun h ↦ hs ⟨hsR, h⟩
    have h' : g (ψ (s, x)) ≤ g y₀ := hmax hmem
    rw [hgψ] at h'
    exact (not_lt.2 h') (hb.trans_le (hh.monotone hbs))

/-- A compact positive closed support `tsupport f ∩ Ioi 0` lies in an interval `[a, b]` with
`0 < a`. -/
theorem _root_.IsCompact.exists_pos_tsupport_inter_Ioi_subset_Icc {f : ℝ → F}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) : ∃ a b : ℝ, 0 < a ∧ tsupport f ∩ Ioi 0 ⊆ Icc a b := by
  rcases (tsupport f ∩ Ioi 0).eq_empty_or_nonempty with he | hne
  · exact ⟨1, 0, one_pos, he ▸ empty_subset _⟩
  · obtain ⟨a, ⟨-, ha⟩, hmin⟩ := hc.exists_isLeast hne
    obtain ⟨b, hb⟩ := hc.bddAbove
    exact ⟨a, b, ha, fun t ht ↦ ⟨hmin ht, hb ht⟩⟩

/-- A function vanishing on `(0, ∞)` off an interval `[a, b]` with `0 < a` has compact positive
closed support `tsupport f ∩ Ioi 0`. -/
theorem isCompact_tsupport_inter_Ioi_of_support_inter_Ioi_subset_Icc {f : ℝ → F} {a b : ℝ}
    (ha : 0 < a) (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b) :
    IsCompact (tsupport f ∩ Ioi 0) := by
  -- `Ioi 0` is open, so the positive closed support lies in the closure of the positive support.
  have hts : tsupport f ∩ Ioi 0 ⊆ Icc a b := by
    rw [inter_comm]
    exact isOpen_Ioi.inter_closure.trans (closure_minimal (by rwa [inter_comm]) isClosed_Icc)
  rw [show tsupport f ∩ Ioi 0 = tsupport f ∩ Icc a b from Subset.antisymm
    (subset_inter inter_subset_left hts)
    (inter_subset_inter_right _ fun x hx ↦ ha.trans_le hx.1)]
  exact isCompact_Icc.inter_left (isClosed_tsupport f)

/-- A function with compact positive closed support vanishes eventually at `∞`. -/
theorem _root_.IsCompact.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi {f : ℝ → F}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) : f =ᶠ[Filter.atTop] 0 := by
  obtain ⟨a, b, -, hab⟩ := hc.exists_pos_tsupport_inter_Ioi_subset_Icc
  filter_upwards [Filter.eventually_gt_atTop (max b 0)] with t ht
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  exact (lt_of_le_of_lt (le_max_left b 0) ht).not_ge
    (hab ⟨h, lt_of_le_of_lt (le_max_right b 0) ht⟩).2

/-- A function with compact positive closed support vanishes on a right neighbourhood of `0`. -/
theorem _root_.IsCompact.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi {f : ℝ → F}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) : f =ᶠ[𝓝[>] 0] 0 := by
  obtain ⟨a, b, ha, hab⟩ := hc.exists_pos_tsupport_inter_Ioi_subset_Icc
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  exact image_eq_zero_of_notMem_tsupport fun h ↦ ht.2.not_ge (hab ⟨h, ht.1⟩).1

/-- Reflecting a function by `y ↦ y⁻¹` preserves compactness of its positive closed support. -/
theorem _root_.IsCompact.tsupport_comp_inv_inter_Ioi {f : ℝ → F}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) : IsCompact (tsupport (fun y ↦ f y⁻¹) ∩ Ioi 0) := by
  set K : Set ℝ := Inv.inv '' (tsupport f ∩ Ioi 0)
  have hK : IsCompact K :=
    hc.image_of_continuousOn (continuousOn_inv₀.mono fun y hy ↦ ne_of_gt hy.2)
  have hKpos : K ⊆ Ioi 0 := by
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact inv_pos.mpr hy
  have hsupp : tsupport (fun y ↦ f y⁻¹) ⊆ K ∪ Iic 0 := by
    refine closure_minimal (fun y hy ↦ ?_) (hK.isClosed.union isClosed_Iic)
    rcases le_or_gt y 0 with h | h
    · exact Or.inr h
    · exact Or.inl ⟨y⁻¹, ⟨subset_tsupport f hy, inv_pos.mpr h⟩, inv_inv y⟩
  have heq : tsupport (fun y ↦ f y⁻¹) ∩ Ioi 0 = tsupport (fun y ↦ f y⁻¹) ∩ K := by
    ext y
    refine ⟨fun hy ↦ ⟨hy.1, ?_⟩, fun hy ↦ ⟨hy.1, hKpos hy.2⟩⟩
    rcases hsupp hy.1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hy.2)
  rw [heq]
  exact hK.inter_left (isClosed_tsupport _)

end TauCeti
