/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Data.EReal.Basic
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Extended-real limits, `limsup`, local bounds, and lower semicontinuity lemmas

Complements `Mathlib.Topology.Instances.EReal.Lemmas` with limit, `limsup`, local bound, and lower
semicontinuity lemmas for `EReal`-valued families:

* `ContinuousAt.exists_eventually_le_real_of_ne_top`: an `EReal`-valued function continuous at a
  point where it is not `⊤` is bounded above by a real constant near that point.
* `EReal.tendsto_comap_coe_iff`: the limit of a function on `ℝ` along the preimage of a filter `l`
  on `EReal` that contains an open interval is the limit of its composition with `EReal.toReal`
  along `l`.
* `EReal.continuous_rec`: a continuous function on `ℝ` with limits at `±∞`, extended to `EReal` by
  these limits, is continuous.
* `EReal.tendsto_coe_mul_add_coe_mul_sub`: weighted sums `s a + t b - r` with nonnegative real
  weights and a real correction preserve limits when both endpoint limits are different from `⊤`
  (allowing endpoint limits equal to `⊥`).
* `EReal.limsup_mul_eq_of_tendsto_one`: multiplying an `EReal`-valued family by factors converging
  to `1` preserves its `limsup`.
* `EReal.limsup_coe_add`, `EReal.liminf_coe_add`: adding a real constant commutes with `limsup`
  and `liminf`.
* `EReal.liminf_mul_eq_of_tendsto_one`: multiplying an `EReal`-valued family by factors converging
  to `1` preserves its `liminf`.
* `EReal.limsup_add_of_right_tendsto` and `EReal.liminf_add_of_right_tendsto`: adding an
  `EReal`-valued family converging to `c` shifts `limsup` and `liminf` by `c` whenever the sum is
  not indeterminate.
* `EReal.limsup_add_div_natCast_add` and `EReal.liminf_add_div_natCast_add`: adding a real
  constant `c` to the numerator and shifting the denominator from `n` to `n + k` preserves the
  extended-real `limsup` and `liminf` of `t n / n`.
* `EReal.tendsto_natCeil_mul_div_atTop`: `⌈a * n⌉₊ / n → a` in `EReal` for real `a ≥ 0`, the
  `EReal` form of Mathlib's `tendsto_nat_ceil_mul_div_atTop`.
* `EReal.isBoundedUnder_le_of_limsup_ne_top` and `EReal.isBoundedUnder_ge_of_liminf_ne_bot`: a real
  function whose upper limit in `EReal` is not `⊤` is eventually bounded above, and one whose lower
  limit is not `⊥` is eventually bounded below.
* `EReal.isBoundedUnder_abs_of_limsup_ne_top_of_liminf_ne_bot`: a real function whose lower and
  upper limits in `EReal` are finite is eventually bounded in absolute value.
* `EReal.Tendsto.add`: limits of sums of `EReal`-valued families add, whenever the sum of the
  limits is defined.
* `EReal.Tendsto.const_mul_top` and `EReal.Tendsto.add_const_top`: positive scaling and real
  translation preserve convergence to `⊤`.
* `LowerSemicontinuous.ereal_add`: sums of lower semicontinuous extended-real functions are lower
  semicontinuous.
* `LowerSemicontinuous.ereal_const_mul`: nonnegative scaling preserves lower semicontinuity.
* `LowerSemicontinuous.ereal_toENNReal`: truncating a lower semicontinuous extended-real function
  to `ℝ≥0∞` keeps it lower semicontinuous.
* `LowerSemicontinuous.ereal_sub_toENNReal`: real shifts and truncation preserve lower
  semicontinuity.
* `LowerSemicontinuous.toENNReal_coe_add`: truncating to `ℝ≥0∞` the sum of a lower
  semicontinuous `ℝ≥0∞`-valued function and a lower semicontinuous extended-real function keeps it
  lower semicontinuous.
* `LowerSemicontinuousOn.ereal_sub_coe`: subtracting an upper semicontinuous real function from a
  lower semicontinuous extended-real function preserves lower semicontinuity on a set.
* `LowerSemicontinuousOn.exists_forall_coe_le`: an extended-real function lower semicontinuous on
  a compact set and never `⊥` there has a real lower bound there.
* `IsCompact.isClosed_setOf_exists_le`: real vectors majorizing a family of lower
  semicontinuous extended-real functions at a common point of a compact set form a closed set.
* `UpperSemicontinuousOn.ereal_sub_coe`: subtracting a continuous real function from an upper
  semicontinuous extended-real function keeps it upper semicontinuous.
* `UpperSemicontinuousOn.ereal_neg` and `LowerSemicontinuousOn.ereal_neg`: negation exchanges
  upper and lower semicontinuity of extended-real functions.
-/

public section

open Filter Topology

/-- An extended-real function continuous at a point where its value is not `⊤` is bounded
above by a real constant near that point. -/
theorem ContinuousAt.exists_eventually_le_real_of_ne_top {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {x : E} (hc : ContinuousAt f x) (hx : f x ≠ ⊤) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  obtain ⟨M, hM⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hx)
  exact ⟨M, (hc.eventually (gt_mem_nhds hM.1)).mono fun _ h ↦ h.le⟩

namespace EReal

/-- Let `l` be a filter on `EReal` that contains an open interval, such as `𝓝[<] b` for `b ≠ ⊥`. A
function `f` on `ℝ` tends to `l'` along the preimage of `l` in `ℝ` iff `f ∘ EReal.toReal` tends to
`l'` along `l`. -/
theorem tendsto_comap_coe_iff {α : Type*} {f : ℝ → α} {a b : EReal} {l : Filter EReal}
    {l' : Filter α} (hl : Set.Ioo a b ∈ l) :
    Tendsto f (comap ((↑) : ℝ → EReal) l) l' ↔ Tendsto (f ∘ EReal.toReal) l l' := by
  rw [← image_coe_preimage_Ioo] at hl
  rw [← tendsto_comap'_iff (mem_of_superset hl (Set.image_subset_range _ _))]
  exact tendsto_congr fun x ↦ by simp

/-- A continuous function `f` on `ℝ` with the limits `a` at `-∞` and `b` at `+∞` extends to a
continuous function on `EReal` with the values `a` at `⊥` and `b` at `⊤`. -/
theorem continuous_rec {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : X} (hf : Continuous f)
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    Continuous fun d : EReal ↦ (EReal.rec a f b d : X) := by
  refine continuous_iff_continuousAt.2 fun d ↦ ?_
  induction d with
  | coe x =>
    rw [ContinuousAt, nhds_coe, tendsto_map'_iff]
    exact hf.continuousAt
  | top =>
    rw [continuousAt_iff_punctured_nhds, nhdsWithin_top, tendsto_map'_iff]
    exact hb
  | bot =>
    rw [continuousAt_iff_punctured_nhds, nhdsWithin_bot, tendsto_map'_iff]
    exact ha

/-- **Limits of sums add** in `EReal`, whenever the sum of the limits is defined. -/
protected theorem Tendsto.add {α : Type*} {l : Filter α} {u v : α → EReal} {a b : EReal}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (h : a ≠ ⊤ ∨ b ≠ ⊥) (h' : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun x ↦ u x + v x) l (𝓝 (a + b)) :=
  (continuousAt_add (p := (a, b)) h h').tendsto.comp (hu.prodMk_nhds hv)

/-- Multiplying a family tending to `⊤` by a positive real constant still tends to `⊤`. -/
protected theorem Tendsto.const_mul_top {α : Type*} {l : Filter α} {f : α → EReal}
    {c : ℝ} (hc : 0 < c) (hf : Tendsto f l (𝓝 ⊤)) :
    Tendsto (fun x ↦ (c : EReal) * f x) l (𝓝 ⊤) := by
  simpa [EReal.coe_mul_top_of_pos hc] using EReal.Tendsto.const_mul (a := (c : EReal)) hf
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

/-- Adding a real constant to a family tending to `⊤` still tends to `⊤`. -/
protected theorem Tendsto.add_const_top {α : Type*} {l : Filter α} {f : α → EReal}
    (hf : Tendsto f l (𝓝 ⊤)) (c : ℝ) : Tendsto (fun x ↦ f x + c) l (𝓝 ⊤) := by
  simpa using EReal.Tendsto.add hf tendsto_const_nhds (Or.inr (EReal.coe_ne_bot _))
    (Or.inl top_ne_bot)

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
      have hneg : b * (-u) = -(u * b) := by ext n; simp [mul_neg, mul_comm]
      rwa [hb.limsup_eq, one_mul, hneg, EReal.liminf_neg, EReal.liminf_neg,
        EReal.neg_le_neg_iff] at h2

/-- Adding a real constant commutes with `limsup` in `EReal`. -/
theorem limsup_coe_add {ι : Type*} {l : Filter ι} (c : ℝ) (u : ι → EReal) :
    limsup (fun i ↦ (c : EReal) + u i) l = (c : EReal) + limsup u l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  exact ((monotone_id.const_add (c : EReal)).map_limsup_of_continuousAt u
    ((EReal.continuousAt_add (.inl (coe_ne_top c)) (.inl (coe_ne_bot c))).comp
      (continuousAt_const.prodMk continuousAt_id))).symm

/-- Adding a real constant commutes with `liminf` in `EReal`. -/
theorem liminf_coe_add {ι : Type*} {l : Filter ι} (c : ℝ) (u : ι → EReal) :
    liminf (fun i ↦ (c : EReal) + u i) l = (c : EReal) + liminf u l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  exact ((monotone_id.const_add (c : EReal)).map_liminf_of_continuousAt u
    ((EReal.continuousAt_add (.inl (coe_ne_top c)) (.inl (coe_ne_bot c))).comp
      (continuousAt_const.prodMk continuousAt_id))).symm

/-- If the upper limit of a real function `u` along a filter, taken in `EReal`, is not `⊤`, then `u`
is eventually bounded above along that filter. -/
theorem isBoundedUnder_le_of_limsup_ne_top {α : Type*} {f : Filter α} {u : α → ℝ}
    (h : limsup (fun x ↦ (u x : EReal)) f ≠ ⊤) : IsBoundedUnder (· ≤ ·) f u := by
  obtain ⟨C, hC, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 h)
  exact isBoundedUnder_of_eventually_le
    ((eventually_lt_of_limsup_lt hC).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.1 hx).le)

/-- If the lower limit of a real function `u` along a filter, taken in `EReal`, is not `⊥`, then `u`
is eventually bounded below along that filter. -/
theorem isBoundedUnder_ge_of_liminf_ne_bot {α : Type*} {f : Filter α} {u : α → ℝ}
    (h : liminf (fun x ↦ (u x : EReal)) f ≠ ⊥) : IsBoundedUnder (· ≥ ·) f u := by
  refine isBoundedUnder_le_neg.1 (isBoundedUnder_le_of_limsup_ne_top ?_)
  simp only [EReal.coe_neg]
  rwa [← Pi.neg_def, EReal.limsup_neg, ne_eq, EReal.neg_eq_top_iff]

/-- **Finite lower and upper limits bound a real function.** If the upper limit of a real function
`u` along a filter, taken in `EReal`, is not `⊤` and its lower limit is not `⊥`, then `|u|` is
eventually bounded along that filter. -/
theorem isBoundedUnder_abs_of_limsup_ne_top_of_liminf_ne_bot {α : Type*} {f : Filter α}
    {u : α → ℝ} (hsup : limsup (fun x ↦ (u x : EReal)) f ≠ ⊤)
    (hinf : liminf (fun x ↦ (u x : EReal)) f ≠ ⊥) :
    IsBoundedUnder (· ≤ ·) f fun x ↦ |u x| :=
  isBoundedUnder_le_abs.2
    ⟨isBoundedUnder_le_of_limsup_ne_top hsup, isBoundedUnder_ge_of_liminf_ne_bot hinf⟩

/-- Multiplying an `EReal`-valued family by factors converging to `1` preserves its `liminf`. -/
theorem liminf_mul_eq_of_tendsto_one {ι : Type*} {l : Filter ι} {u b : ι → EReal}
    (hb : Tendsto b l (𝓝 1)) :
    liminf (u * b) l = liminf u l := by
  have hneg : -(u * b) = (-u) * b := by ext n; simp
  exact neg_injective (by simpa only [← hneg, EReal.limsup_neg] using
    limsup_mul_eq_of_tendsto_one (u := -u) hb)

/-- Adding an `EReal`-valued family converging to `c` shifts `limsup` by `c` whenever the sum
`limsup u l + c` is not indeterminate. -/
theorem limsup_add_of_right_tendsto {ι : Type*} {l : Filter ι} {u a : ι → EReal} {c : EReal}
    (ha : Tendsto a l (𝓝 c)) (h₁ : limsup u l ≠ ⊥ ∨ c ≠ ⊤) (h₂ : limsup u l ≠ ⊤ ∨ c ≠ ⊥) :
    limsup (u + a) l = limsup u l + c := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  exact le_antisymm
    ((EReal.limsup_add_le (by rwa [ha.limsup_eq]) (by rwa [ha.limsup_eq])).trans_eq
      (by rw [ha.limsup_eq]))
    (by simpa only [ha.liminf_eq] using EReal.le_limsup_add (u := u) (v := a) (f := l))

/-- Adding an `EReal`-valued family converging to `c` shifts `liminf` by `c` whenever the sum
`liminf u l + c` is not indeterminate. -/
theorem liminf_add_of_right_tendsto {ι : Type*} {l : Filter ι} {u a : ι → EReal} {c : EReal}
    (ha : Tendsto a l (𝓝 c)) (h₁ : liminf u l ≠ ⊥ ∨ c ≠ ⊤) (h₂ : liminf u l ≠ ⊤ ∨ c ≠ ⊥) :
    liminf (u + a) l = liminf u l + c := by
  rcases l.eq_or_neBot with rfl | _
  · simp only [liminf_bot] at h₂ ⊢
    exact (EReal.top_add_of_ne_bot (h₂.resolve_left (not_not.mpr rfl))).symm
  refine le_antisymm ?_
    (by simpa only [ha.liminf_eq] using EReal.le_liminf_add (u := u) (v := a) (f := l))
  rw [add_comm u a, add_comm (liminf u l) c]
  exact (EReal.liminf_add_le (by rw [ha.limsup_eq]; exact h₂.symm)
    (by rw [ha.limsup_eq]; exact h₁.symm)).trans_eq (by rw [ha.limsup_eq])

private theorem tendsto_div_natCast_add_and_eventuallyEq (t : ℕ → ℝ) (c k : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) / ((n : ℝ) + k) : ℝ) : EReal)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ((c / ((n : ℝ) + k) : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) ∧
    (fun n : ℕ ↦ (((t n + c) / ((n : ℝ) + k) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ ((t n / n : ℝ) : EReal)) *
        (fun n : ℕ ↦ (((n : ℝ) / ((n : ℝ) + k) : ℝ) : EReal)) +
        (fun n : ℕ ↦ ((c / ((n : ℝ) + k) : ℝ) : EReal)) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + k) atTop atTop :=
    tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop
  refine ⟨EReal.tendsto_coe.mpr (tendsto_natCast_div_add_atTop k),
    EReal.tendsto_coe.mpr (hden.const_div_atTop c), ?_⟩
  filter_upwards [eventually_ne_atTop 0, hden.eventually_ne_atTop 0] with n hn hnk
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Pi.add_apply, Pi.mul_apply, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  field_simp [hn', hnk]

/-- Adding a real constant `c` to the numerator and shifting the denominator from `n` to `n + k`
preserves the extended-real `limsup` of `t n / n`. -/
theorem limsup_add_div_natCast_add (t : ℕ → ℝ) (c k : ℝ) :
    limsup (fun n : ℕ ↦ (((t n + c) / ((n : ℝ) + k) : ℝ) : EReal)) atTop =
      limsup (fun n : ℕ ↦ ((t n / n : ℝ) : EReal)) atTop := by
  obtain ⟨hb, ha, heq⟩ := tendsto_div_natCast_add_and_eventuallyEq t c k
  rw [limsup_congr heq, limsup_add_of_right_tendsto ha (.inr (EReal.coe_ne_top 0))
    (.inr (EReal.coe_ne_bot 0)), EReal.coe_zero, add_zero, limsup_mul_eq_of_tendsto_one hb]

/-- Adding a real constant `c` to the numerator and shifting the denominator from `n` to `n + k`
preserves the extended-real `liminf` of `t n / n`. -/
theorem liminf_add_div_natCast_add (t : ℕ → ℝ) (c k : ℝ) :
    liminf (fun n : ℕ ↦ (((t n + c) / ((n : ℝ) + k) : ℝ) : EReal)) atTop =
      liminf (fun n : ℕ ↦ ((t n / n : ℝ) : EReal)) atTop := by
  obtain ⟨hb, ha, heq⟩ := tendsto_div_natCast_add_and_eventuallyEq t c k
  rw [liminf_congr heq, liminf_add_of_right_tendsto ha (.inr (EReal.coe_ne_top 0))
    (.inr (EReal.coe_ne_bot 0)), EReal.coe_zero, add_zero, liminf_mul_eq_of_tendsto_one hb]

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

/-- Multiplication by a nonnegative real constant preserves lower semicontinuity. -/
theorem LowerSemicontinuous.ereal_const_mul {c : ℝ} (hc : 0 ≤ c) {X : Type*}
    [TopologicalSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun x ↦ (c : EReal) * f x :=
  (EReal.continuous_coe_mul c).comp_lowerSemicontinuous hf fun _ _ h ↦
    mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc)

/-- Truncating a lower semicontinuous extended-real function to `ℝ≥0∞` gives a lower
semicontinuous function. -/
theorem LowerSemicontinuous.ereal_toENNReal {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous fun x ↦ (f x).toENNReal :=
  EReal.continuous_toENNReal.comp_lowerSemicontinuous hf fun _ _ ↦ EReal.toENNReal_le_toENNReal

/-- Subtracting a real constant and truncating to `ℝ≥0∞` preserves lower semicontinuity. -/
theorem LowerSemicontinuous.ereal_sub_toENNReal {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) (a : ℝ) :
    LowerSemicontinuous fun x ↦ (f x - (a : EReal)).toENNReal := by
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  exact (hf.ereal_add lowerSemicontinuous_const).ereal_toENNReal

/-- Adding a lower semicontinuous extended-real function to a lower semicontinuous
`ℝ≥0∞`-valued function and truncating the sum back to `ℝ≥0∞` gives a lower semicontinuous
function. -/
theorem LowerSemicontinuous.toENNReal_coe_add {X : Type*} [TopologicalSpace X] {f : X → ENNReal}
    {g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun x ↦ ((f x : EReal) + g x).toENNReal :=
  ((continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hf
    fun _ _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2).ereal_add hg).ereal_toENNReal

/-- Subtracting an upper semicontinuous real function from a lower semicontinuous extended-real
function preserves lower semicontinuity on a set. -/
theorem LowerSemicontinuousOn.ereal_sub_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} {A : Set X} (hf : LowerSemicontinuousOn f A) (hg : UpperSemicontinuousOn g A) :
    LowerSemicontinuousOn (fun x ↦ f x - g x) A := by
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  exact hf.add'
    (continuous_coe_real_ereal.comp_lowerSemicontinuousOn hg.neg EReal.coe_strictMono.monotone)
    (fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

/-- An extended-real function lower semicontinuous on a compact set and never `⊥` there is
bounded below there by a real constant. -/
theorem LowerSemicontinuousOn.exists_forall_coe_le {X : Type*} [TopologicalSpace X]
    {f : X → EReal} {K : Set X} (hK : IsCompact K) (hf : LowerSemicontinuousOn f K)
    (hbot : ∀ x ∈ K, f x ≠ ⊥) : ∃ c : ℝ, ∀ x ∈ K, (c : EReal) ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hx ↦ hx.elim⟩
  obtain ⟨a, ha, hmin⟩ := hf.exists_isMinOn hne hK
  obtain ⟨c, -, hc⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot a ha))
  exact ⟨c, fun x hx ↦ hc.le.trans (hmin hx)⟩

/-- The real vectors lying above the values of a family of lower semicontinuous functions at a
common point of a compact set form a closed set. -/
theorem IsCompact.isClosed_setOf_exists_le {W ι : Type*} [TopologicalSpace W] {K : Set W}
    (hK : IsCompact K) {g : ι → W → EReal} (hg : ∀ i, LowerSemicontinuousOn (g i) K) :
    IsClosed {v : ι → ℝ | ∃ y ∈ K, ∀ i, g i y ≤ v i} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hS : IsClosed {q : (ι → ℝ) × K | ∀ i, g i q.2 ≤ q.1 i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    exact (lowerSemicontinuous_restrict_iff.2 (hg i)).isClosed_epigraph.preimage
      (continuous_snd.prodMk
        (continuous_coe_real_ereal.comp ((continuous_apply i).comp continuous_fst)))
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext v
  simp

/-- Subtracting a continuous real function from an upper semicontinuous extended-real function
keeps it upper semicontinuous on a set. -/
theorem UpperSemicontinuousOn.ereal_sub_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} {s : Set X} (hf : UpperSemicontinuousOn f s) (hg : ContinuousOn g s) :
    UpperSemicontinuousOn (fun x ↦ f x - g x) s := by
  simp_rw [sub_eq_add_neg]
  exact hf.add' (continuous_neg.comp_continuousOn
    (continuous_coe_real_ereal.comp_continuousOn hg)).upperSemicontinuousOn
    fun _ _ ↦ EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))

/-- The negative of an upper semicontinuous extended-real function is lower semicontinuous. -/
theorem UpperSemicontinuousOn.ereal_neg {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {s : Set X} (hf : UpperSemicontinuousOn f s) : LowerSemicontinuousOn (-f) s :=
  continuous_neg.comp_upperSemicontinuousOn_antitone hf fun _ _ h ↦ EReal.neg_le_neg_iff.2 h

/-- The negative of a lower semicontinuous extended-real function is upper semicontinuous. -/
theorem LowerSemicontinuousOn.ereal_neg {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {s : Set X} (hf : LowerSemicontinuousOn f s) : UpperSemicontinuousOn (-f) s :=
  continuous_neg.comp_lowerSemicontinuousOn_antitone hf fun _ _ h ↦ EReal.neg_le_neg_iff.2 h
