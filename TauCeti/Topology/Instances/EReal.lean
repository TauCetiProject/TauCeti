/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extended-real limits, `limsup`, and lower semicontinuity lemmas

Complements `Mathlib.Topology.Instances.EReal.Lemmas` with limit, `limsup`, and lower
semicontinuity lemmas for `EReal`-valued families:

* `EReal.tendsto_coe_mul_add_coe_mul_sub`: weighted sums `s a + t b - r` with nonnegative real
  weights and a real correction preserve limits when both endpoint limits are different from `⊤`
  (allowing endpoint limits equal to `⊥`).
* `EReal.limsup_mul_eq_of_tendsto_one`: multiplying an `EReal`-valued family by factors converging
  to `1` preserves its `limsup`.
* `EReal.coe_max_mul_div`: `(max a (c * r) / r : EReal) = max (a / r : EReal) c` for `r > 0`.
* `EReal.limsup_mul_add_eq_of_tendsto` and `EReal.liminf_mul_add_eq_of_tendsto`: scaling by factors
  converging to `1` and adding terms converging to `0` preserves `limsup` and `liminf`.
* `EReal.tendsto_natCeil_mul_div_atTop`: `⌈a * n⌉₊ / n → a` in `EReal` for real `a ≥ 0`, the
  `EReal` form of Mathlib's `tendsto_nat_ceil_mul_div_atTop`.
* `EReal.Tendsto.add`: limits of sums of `EReal`-valued families add, whenever the sum of the
  limits is defined.
* `EReal.eq_add_of_tendsto_coe_sub`, `EReal.eq_neg_of_tendsto_coe_sub`: extended-real limits of
  differences of real families add, whenever the sum is defined, and change sign under exchange.
* `EReal.eq_zero_of_tendsto_coe_sub_self`, `EReal.eq_top_of_tendsto_coe_sub_of_eq_bot`: the limit
  of the differences of a real family with itself is `0`, and exchanging a difference with limit
  `⊥` gives limit `⊤`.
* `EReal.eq_top_of_tendsto_coe_sub_of_eq_top_of_ne_bot`,
  `EReal.eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top`: a limit `⊤` of differences passes on to
  the sum with a limit other than `⊥`.
* `LowerSemicontinuous.ereal_add`: sums of lower semicontinuous extended-real functions are lower
  semicontinuous.
-/

public section

open Filter Topology

namespace EReal

/-- **Limits of sums add** in `EReal`, whenever the sum of the limits is defined. -/
protected theorem Tendsto.add {α : Type*} {l : Filter α} {u v : α → EReal} {a b : EReal}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (h : a ≠ ⊤ ∨ b ≠ ⊥) (h' : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun x ↦ u x + v x) l (𝓝 (a + b)) :=
  (continuousAt_add (p := (a, b)) h h').tendsto.comp (hu.prodMk_nhds hv)

/-- Weighted sums with nonnegative real weights and a real subtrahend preserve limits when
both endpoint limits are different from `⊤`. Endpoint limits equal to `⊥` are allowed. -/
theorem tendsto_coe_mul_add_coe_mul_sub {ι : Type*} {l : Filter ι}
    {u v : ι → EReal} {a b : EReal} (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 b)) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    Tendsto (fun i ↦ (s : EReal) * u i + (t : EReal) * v i - (r : EReal)) l
      (𝓝 ((s : EReal) * a + (t : EReal) * b - (r : EReal))) := by
  have hmul {c : ℝ} {w : ι → EReal} {d : EReal} (hw : Tendsto w l (𝓝 d)) :
      Tendsto (fun i ↦ (c : EReal) * w i) l (𝓝 ((c : EReal) * d)) :=
    EReal.Tendsto.const_mul hw (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))
  have hadd {u v : ι → EReal} {a b : EReal} (hu : Tendsto u l (𝓝 a))
      (hv : Tendsto v l (𝓝 b)) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
      Tendsto (fun i ↦ u i + v i) l (𝓝 (a + b)) :=
    EReal.Tendsto.add hu hv (.inl ha) (.inr hb)
  have hsa : (s : EReal) * a ≠ ⊤ := by simp [EReal.mul_ne_top, hs, ha]
  have htb : (t : EReal) * b ≠ ⊤ := by simp [EReal.mul_ne_top, ht, hb]
  -- Finite-above limits exclude the indeterminate sum `⊤ + ⊥`.
  have hR := hadd (hadd (hmul hu) (hmul hv) hsa htb)
    (tendsto_const_nhds (x := ((-r : ℝ) : EReal)))
    (EReal.add_ne_top hsa htb) (EReal.coe_ne_top _)
  simpa only [EReal.coe_neg, ← sub_eq_add_neg] using hR

/-- For real `a ≥ 0`, the ratios `⌈a * n⌉₊ / n` tend to `a` in `EReal`. -/
theorem tendsto_natCeil_mul_div_atTop {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ ((⌈a * n⌉₊ : ℕ) : EReal) / n) atTop (𝓝 (a : EReal)) := by
  refine ((continuous_coe_real_ereal.tendsto a).comp
    ((tendsto_nat_ceil_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
  simp [Function.comp_def, EReal.coe_div]

/-- Multiplying an `EReal`-valued family by factors converging to `1` preserves its `limsup`. -/
theorem limsup_mul_eq_of_tendsto_one {ι : Type*} {l : Filter ι} {u b : ι → EReal}
    (hb : Tendsto b l (𝓝 1)) :
    limsup (u * b) l = limsup u l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hb0 : 0 ≤ᶠ[l] b :=
    (hb.eventually (Ioi_mem_nhds (zero_lt_one (α := EReal)))).mono fun _ h ↦ h.le
  by_cases hu : ∃ᶠ n in l, 0 ≤ u n
  · exact le_antisymm
      ((EReal.limsup_mul_le hu hb0 (.inr (by rw [hb.limsup_eq]; exact EReal.coe_ne_top 1))
        (.inr (by simp [hb.limsup_eq]))).trans_eq (by rw [hb.limsup_eq, mul_one]))
      (by simpa [hb.liminf_eq] using EReal.le_limsup_mul hu hb0)
  · push Not at hu
    have hneg_u : 0 ≤ᶠ[l] -u := hu.mono fun _ hn ↦ by simpa using hn.le
    refine le_antisymm ?_ ?_
    · have h1 := EReal.le_liminf_mul hneg_u hb0
      have hneg : (-u) * b = -(u * b) := by ext n; simp [neg_mul]
      rwa [hb.liminf_eq, mul_one, hneg, EReal.liminf_neg, EReal.liminf_neg,
        EReal.neg_le_neg_iff] at h1
    · have h2 := EReal.liminf_mul_le hb0 hneg_u
        (.inl (by simp [hb.limsup_eq]))
        (.inl (by rw [hb.limsup_eq]; exact EReal.coe_ne_top 1))
      have hneg : b * (-u) = -(u * b) := by
        ext n
        rw [Pi.mul_apply, Pi.neg_apply, Pi.neg_apply, Pi.mul_apply, mul_neg, mul_comm]
      rwa [hb.limsup_eq, one_mul, hneg, EReal.liminf_neg, EReal.liminf_neg,
        EReal.neg_le_neg_iff] at h2

/-- For `0 < r`, coercing `max a (c * r) / r` to `EReal` equals `max (a / r : EReal) c`. -/
theorem coe_max_mul_div (a c : ℝ) {r : ℝ} (hr : 0 < r) :
    ((max a (c * r) / r : ℝ) : EReal) = max ((a / r : ℝ) : EReal) (c : EReal) := by
  rw [← max_div_div_right hr.le, mul_div_cancel_right₀ _ hr.ne',
    EReal.coe_strictMono.monotone.map_max]

/-- Multiplying an `EReal`-valued family by factors converging to `1` and adding a perturbation
converging to `0` preserves its `limsup`. -/
theorem limsup_mul_add_eq_of_tendsto {ι : Type*} {l : Filter ι} {u b a : ι → EReal}
    (hb : Tendsto b l (𝓝 1)) (ha : Tendsto a l (𝓝 0)) :
    limsup (u * b + a) l = limsup u l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  exact (le_antisymm
    ((EReal.limsup_add_le (.inr (by simp [ha.limsup_eq]))
      (.inr (by simp [ha.limsup_eq]))).trans (by simp [ha.limsup_eq]))
    (by simpa [ha.liminf_eq] using EReal.le_limsup_add (u := u * b) (v := a) (f := l))).trans
    (EReal.limsup_mul_eq_of_tendsto_one hb)

/-- Multiplying an `EReal`-valued family by factors converging to `1` and adding a perturbation
converging to `0` preserves its `liminf`. -/
theorem liminf_mul_add_eq_of_tendsto {ι : Type*} {l : Filter ι} {u b a : ι → EReal}
    (hb : Tendsto b l (𝓝 1)) (ha : Tendsto a l (𝓝 0)) :
    liminf (u * b + a) l = liminf u l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hneg : -(u * b + a) =ᶠ[l] (-u) * b + (-a) := by
    filter_upwards [ha.eventually (Ioo_mem_nhds (by norm_num : (-1 : EReal) < 0)
      (by norm_num : (0 : EReal) < 1))] with n hn
    obtain ⟨r, hr⟩ : ∃ r : ℝ, a n = r :=
      ⟨(a n).toReal, (EReal.coe_toReal hn.2.ne_top hn.1.ne_bot).symm⟩
    simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, hr]
    by_cases hbot : u n * b n = ⊥; · simp [hbot, ← EReal.coe_neg]
    by_cases htop : u n * b n = ⊤; · simp [htop]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, u n * b n = s :=
      ⟨(u n * b n).toReal, (EReal.coe_toReal htop hbot).symm⟩
    simp only [EReal.neg_mul, hs, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring
  have ha' : Tendsto (-a) l (𝓝 0) :=
    ((continuous_neg.tendsto (0 : EReal)).comp ha).trans (by simp)
  rw [← neg_neg (liminf (u * b + a) l), ← EReal.limsup_neg, limsup_congr hneg,
    EReal.limsup_mul_add_eq_of_tendsto hb ha', ← EReal.liminf_neg, neg_neg]

/-- **Limits of differences add** in `EReal`, whenever the sum of the limits is defined: if
`x - y → a`, `y - z → b` and `x - z → c` in `EReal`, then `c = a + b`. -/
theorem eq_add_of_tendsto_coe_sub {α : Type*} {l : Filter α} [l.NeBot] {x y z : α → ℝ}
    {a b c : EReal} (ha : Tendsto (fun n ↦ ((x n - y n : ℝ) : EReal)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ ((y n - z n : ℝ) : EReal)) l (𝓝 b))
    (hc : Tendsto (fun n ↦ ((x n - z n : ℝ) : EReal)) l (𝓝 c)) (h : a ≠ ⊤ ∨ b ≠ ⊥)
    (h' : a ≠ ⊥ ∨ b ≠ ⊤) : c = a + b := by
  refine tendsto_nhds_unique hc <| (EReal.Tendsto.add ha hb h h').congr fun n ↦ ?_
  rw [← coe_add, sub_add_sub_cancel]

/-- **Limits of opposite differences are opposite** in `EReal`: if `x - y → a` and `y - x → b`,
then `b = -a`. -/
theorem eq_neg_of_tendsto_coe_sub {α : Type*} {l : Filter α} [l.NeBot] {x y : α → ℝ}
    {a b : EReal} (ha : Tendsto (fun n ↦ ((x n - y n : ℝ) : EReal)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ ((y n - x n : ℝ) : EReal)) l (𝓝 b)) : b = -a := by
  refine tendsto_nhds_unique hb (((continuous_neg.tendsto a).comp ha).congr fun n ↦ ?_)
  rw [Function.comp_apply, ← coe_neg, _root_.neg_sub]

/-- The limit of the differences of a real family with itself is `0`. -/
theorem eq_zero_of_tendsto_coe_sub_self {α : Type*} {l : Filter α} [l.NeBot] {x : α → ℝ}
    {a : EReal} (ha : Tendsto (fun n ↦ ((x n - x n : ℝ) : EReal)) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique ha (by simp)

/-- If `x - y → ⊥` and `y - x → b` in `EReal`, then `b = ⊤`. -/
theorem eq_top_of_tendsto_coe_sub_of_eq_bot {α : Type*} {l : Filter α} [l.NeBot] {x y : α → ℝ}
    {a b : EReal} (ha : Tendsto (fun n ↦ ((x n - y n : ℝ) : EReal)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ ((y n - x n : ℝ) : EReal)) l (𝓝 b)) (ha' : a = ⊥) : b = ⊤ := by
  rw [eq_neg_of_tendsto_coe_sub ha hb, ha', neg_bot]

/-- **Limits of differences pass `⊤` on**: if `x - y → ⊤` and `y - z → b ≠ ⊥` in `EReal`, then
`x - z → ⊤`. -/
theorem eq_top_of_tendsto_coe_sub_of_eq_top_of_ne_bot {α : Type*} {l : Filter α} [l.NeBot]
    {x y z : α → ℝ} {a b c : EReal} (ha : Tendsto (fun n ↦ ((x n - y n : ℝ) : EReal)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ ((y n - z n : ℝ) : EReal)) l (𝓝 b))
    (hc : Tendsto (fun n ↦ ((x n - z n : ℝ) : EReal)) l (𝓝 c)) (ha' : a = ⊤) (hb' : b ≠ ⊥) :
    c = ⊤ := by
  rw [eq_add_of_tendsto_coe_sub ha hb hc (.inr hb') (.inl (by simp [ha'])), ha',
    top_add_of_ne_bot hb']

/-- **Limits of differences pass `⊤` on**: if `x - y → a ≠ ⊥` and `y - z → ⊤` in `EReal`, then
`x - z → ⊤`. -/
theorem eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top {α : Type*} {l : Filter α} [l.NeBot]
    {x y z : α → ℝ} {a b c : EReal} (ha : Tendsto (fun n ↦ ((x n - y n : ℝ) : EReal)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ ((y n - z n : ℝ) : EReal)) l (𝓝 b))
    (hc : Tendsto (fun n ↦ ((x n - z n : ℝ) : EReal)) l (𝓝 c)) (ha' : a ≠ ⊥) (hb' : b = ⊤) :
    c = ⊤ := by
  rw [eq_add_of_tendsto_coe_sub ha hb hc (.inr (by simp [hb'])) (.inl ha'), hb',
    add_top_of_ne_bot ha']

end EReal

/-- The sum of two lower semicontinuous extended-real functions is lower semicontinuous. -/
theorem LowerSemicontinuous.ereal_add {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy
  have hfbot : f x ≠ ⊥ := by
    intro h
    simp [h] at hy
  have hgbot : g x ≠ ⊥ := by
    intro h
    simp [h] at hy
  exact LowerSemicontinuousAt.add' (hf x) (hg x)
    (EReal.continuousAt_add (.inr hgbot) (.inl hfbot)) y hy
