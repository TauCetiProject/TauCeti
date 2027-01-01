/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Topology.Compactness.Compact

/-!
# Bounds and limits of periodic functions on the real line

A family `f t x`, periodic in the real parameter `t` with a nonzero period and jointly continuous
in `(t, x)` with `x` in a compact space, is bounded
(`Function.Periodic.exists_bound_of_continuous_uncurry`). This is the parametrised version of
Mathlib's `Function.Periodic.isBounded_of_continuous`; time-periodic Hamiltonians on a compact
manifold are the basic example. Its unparametrised case is that a continuous periodic function
`f : ℝ → E` with nonzero period is bounded in norm (`Function.Periodic.exists_forall_norm_le`).

A function `f` into a normed division ring with a multiplier under translation,
`f (x + c) = ρ f x`, is bounded when `‖ρ‖ = 1`, provided it is continuous on `ℝ` and `c ≠ 0`
(`Function.isBounded_range_of_forall_add_eq_mul`), and unbounded when `‖ρ‖ ≠ 1`, unless it
vanishes (`Function.not_isBounded_range_of_forall_add_eq_mul`). These are the two behaviours
of the Floquet solutions of a linear differential equation with periodic coefficients. A bounded
`f` with `f (x + 2c) - σ f (x + c) = ρ (f (x + c) - σ f x)`, `‖ρ‖ ≠ 1` and `‖σ‖ ≠ 1` vanishes
(`Function.eq_zero_of_forall_add_add_sub_mul_eq_mul`). Along the positive direction, a function
`f : ℝ → 𝕜` with `f (x + c) = ρ f x` and `c ≥ 0` tends to zero at `+∞` when it is continuous and
`‖ρ‖ < 1`, for `𝕜` a seminormed ring (`Function.tendsto_atTop_nhds_zero_of_forall_add_eq_mul`), and
is unbounded at `+∞` when `‖ρ‖ > 1` and `f ≠ 0`, for `𝕜` a normed division ring
(`Function.not_isBoundedUnder_atTop_of_forall_add_eq_mul`).
A function `f` into `ℝ` or `ℂ` with `f (x + c) = s f x + a P x`, where `P (x + c) = s P x`,
`‖s‖ = 1`, `a ≠ 0` and `P ≠ 0`, grows linearly and is unbounded
(`Function.not_isBounded_range_of_forall_add_eq_mul_add`); this is the behaviour of the
non-Floquet solutions when the multiplier is repeated.

Let `f : α × ℝ → X` be periodic of a period `c > 0` in the real variable, such as a map of a
cylinder read in coordinates `(s, t)` with an angular coordinate `t`. If `f` converges along `l` at
every angle `t ∈ [0, c]` within `[0, c]`, to `L t` for a `c`-periodic `L`, then it converges at
every angle `t ∈ ℝ` (`TauCeti.tendsto_prod_nhds_of_periodic_of_tendsto_nhdsWithin_Icc`). A
property of the points `(a, t)` which is `c`-periodic in `t` and holds eventually near every
`(a, t)` with `t ∈ [0, c]`, as `a` runs along `l`, eventually holds for all `t` at once
(`TauCeti.eventually_forall_of_periodic_of_forall_eventually_prod_nhds`). Likewise such a
property that eventually holds for all `t ∈ [0, c]` eventually holds for all `t`
(`TauCeti.eventually_forall_of_periodic_of_forall_mem_Icc`). If `f (a, t)` converges to
`L t` at every angle `t ∈ [0, c]` within `[0, c]`, for any `L`, then eventually along `l` the points
`(t, f (a, t))` of `AddCircle c × X` lie in any given open set containing the graph of `L` over
`[0, c]`, for all angles `t` at once
(`TauCeti.eventually_forall_mem_of_periodic_of_tendsto_nhdsWithin_Icc`).

A `1`-periodic function on `ℝ`, such as a loop read as a periodic curve, is determined by its
values on the unit interval `I` (`Function.Periodic.eq_of_forall_unitInterval`).
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Function

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in
`(t, x)` with `x` in a compact space, is bounded. -/
theorem Periodic.exists_bound_of_continuous_uncurry {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddGroup E] {f : ℝ → X → E} {c : ℝ} (hf : Periodic f c)
    (hc : c ≠ 0) (hcont : Continuous (uncurry f)) : ∃ B, ∀ t x, ‖f t x‖ ≤ B := by
  -- A positive period of `f`.
  have hf' : Periodic f |c| := by
    rcases abs_choice c with h | h <;> rw [h]
    exacts [hf, hf.neg]
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := |c|)).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun t x ↦ ?_⟩
  obtain ⟨t', ht', hft⟩ := hf'.exists_mem_Ico₀ (abs_pos.2 hc) t
  simpa only [hft, uncurry_apply_pair] using hB (t', x) ⟨Ico_subset_Icc_self ht', mem_univ x⟩

/-- A continuous periodic function `f : ℝ → E` with nonzero period, valued in a seminormed group,
is bounded in norm: there is a `B` with `‖f t‖ ≤ B` for all `t`. -/
theorem Periodic.exists_forall_norm_le {E : Type*} [SeminormedAddGroup E] {f : ℝ → E} {c : ℝ}
    (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : ∃ B, ∀ t, ‖f t‖ ≤ B := by
  obtain ⟨B, hB⟩ := Periodic.exists_bound_of_continuous_uncurry (X := Unit)
    (f := fun t _ ↦ f t) (fun t ↦ funext fun _ ↦ hp t) hc (hf.comp continuous_fst)
  exact ⟨B, fun t ↦ hB t ()⟩

/-- A continuous function `f : ℝ → 𝕜` with a multiplier of norm one under a nonzero translation,
`f (x + c) = ρ f x` with `‖ρ‖ = 1`, is bounded. -/
theorem isBounded_range_of_forall_add_eq_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] {f : ℝ → 𝕜}
    {c : ℝ} {ρ : 𝕜} (h : ∀ x, f (x + c) = ρ * f x) (hρ : ‖ρ‖ = 1) (hc : c ≠ 0)
    (hf : Continuous f) : Bornology.IsBounded (range f) := by
  have hp : Periodic (fun x ↦ ‖f x‖) c := fun x ↦ by simp [h, hρ]
  obtain ⟨B, hB⟩ := hp.exists_forall_norm_le hc hf.norm
  exact isBounded_iff_forall_norm_le.2 ⟨B, by
    rintro _ ⟨x, rfl⟩
    simpa using hB x⟩

/-- A function `f` into a normed division ring with a multiplier of norm other than one under a
translation, `f (x + c) = ρ f x` with `‖ρ‖ ≠ 1`, is unbounded unless it vanishes: its values grow
like `‖ρ‖ⁿ` along `x + n c` if `‖ρ‖ > 1`, and along `x - n c` if `‖ρ‖ < 1`. -/
theorem not_isBounded_range_of_forall_add_eq_mul {A 𝕜 : Type*} [AddGroup A]
    [NormedDivisionRing 𝕜] {f : A → 𝕜} {c : A} {ρ : 𝕜} (h : ∀ x, f (x + c) = ρ * f x)
    (hρ : ‖ρ‖ ≠ 1) (hf : f ≠ 0) : ¬ Bornology.IsBounded (range f) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact hx₀ (by simpa using h (x₀ - c))
  -- A multiplier `σ` with `‖σ‖ > 1`, for the translation by `c` or by `-c`.
  obtain ⟨d, σ, hσ, hσ1⟩ : ∃ (d : A) (σ : 𝕜), (∀ x, f (x + d) = σ * f x) ∧ 1 < ‖σ‖ := by
    rcases hρ.lt_or_gt with hlt | hgt
    · refine ⟨-c, ρ⁻¹, fun x ↦ ?_, ?_⟩
      · rw [eq_inv_mul_iff_mul_eq₀ hρ0, ← h, neg_add_cancel_right]
      · rw [norm_inv]
        exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hρ0, hlt⟩
    · exact ⟨c, ρ, h, hgt⟩
  rintro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖f x₀‖) hσ1
  have hle := hC _ ⟨x₀ + n • d, rfl⟩
  rw [apply_add_nsmul_eq_pow_mul hσ, norm_mul, norm_pow] at hle
  rw [div_lt_iff₀ (norm_pos_iff.2 hx₀)] at hn
  exact hle.not_gt hn

/-- A bounded function `f` into a normed division ring with
`f (x + c + c) - σ f (x + c) = ρ (f (x + c) - σ f x)`, `‖ρ‖ ≠ 1` and `‖σ‖ ≠ 1`, vanishes: the
bounded function `f (x + c) - σ f x` has the multiplier `ρ`, so it vanishes, and then `f` has the
multiplier `σ`. This is the step behind the instability of Hill-type equations whose two
multipliers have norm other than one. -/
theorem eq_zero_of_forall_add_add_sub_mul_eq_mul {A 𝕜 : Type*} [AddGroup A]
    [NormedDivisionRing 𝕜] {f : A → 𝕜} {c : A} {ρ σ : 𝕜}
    (h : ∀ x, f (x + c + c) - σ * f (x + c) = ρ * (f (x + c) - σ * f x)) (hρ : ‖ρ‖ ≠ 1)
    (hσ : ‖σ‖ ≠ 1) (hb : Bornology.IsBounded (range f)) : f = 0 := by
  have hub : Bornology.IsBounded (range fun x ↦ f (x + c) - σ * f x) := by
    refine (hb.sub ((lipschitzWith_smul σ).isBounded_image hb)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact sub_mem_sub (mem_range_self _) (mem_image_of_mem _ (mem_range_self x))
  have hu0 : (fun x ↦ f (x + c) - σ * f x) = 0 := by
    by_contra hu
    exact not_isBounded_range_of_forall_add_eq_mul h hρ hu hub
  by_contra hf
  exact not_isBounded_range_of_forall_add_eq_mul (fun x ↦ sub_eq_zero.1 (congrFun hu0 x)) hσ hf hb

/-- A continuous function `f : ℝ → 𝕜` into a seminormed ring with a multiplier of norm less than
one under a nonnegative translation, `f (x + c) = ρ f x` with `‖ρ‖ < 1` and `c ≥ 0`, tends to zero
at `+∞`. -/
theorem tendsto_atTop_nhds_zero_of_forall_add_eq_mul {𝕜 : Type*} [SeminormedRing 𝕜]
    {f : ℝ → 𝕜} {c : ℝ} {ρ : 𝕜} (h : ∀ x, f (x + c) = ρ * f x) (hρ : ‖ρ‖ < 1) (hc : 0 ≤ c)
    (hf : Continuous f) : Tendsto f atTop (𝓝 0) := by
  rcases hc.eq_or_lt with rfl | hc
  · -- for `c = 0`, `‖f x‖ ≤ ‖ρ‖ ‖f x‖` forces `‖f x‖ = 0`
    refine squeeze_zero_norm (a := fun _ ↦ 0) (fun x ↦ ?_) tendsto_const_nhds
    have hx := (congrArg norm (h x)).trans_le (norm_mul_le _ _)
    rw [add_zero] at hx
    nlinarith [norm_nonneg (f x), norm_nonneg ρ]
  -- for `c > 0`, on `[n c, (n + 1) c]` with `n ≥ 1`, `f` is bounded by `‖ρ‖ⁿ` times a bound of
  -- `f` on `[0, c]`
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c)).exists_bound_of_continuousOn
    hf.continuousOn
  have hle : ∀ x, c ≤ x → ‖f x‖ ≤ ‖ρ‖ ^ ⌊x / c⌋₊ * B := fun x hx ↦ by
    -- `x = t + n c` with `n = ⌊x / c⌋₊ ≥ 1` and `t ∈ [0, c]`
    have hn : 0 < ⌊x / c⌋₊ := Nat.floor_pos.2 ((one_le_div hc).2 hx)
    have h₁ : (⌊x / c⌋₊ : ℝ) * c ≤ x :=
      (le_div_iff₀ hc).1 (Nat.floor_le (div_nonneg (hc.le.trans hx) hc.le))
    have h₂ : x < (⌊x / c⌋₊ + 1) * c := (div_lt_iff₀ hc).1 (Nat.lt_floor_add_one (x / c))
    have hx' := apply_add_nsmul_eq_pow_mul h ⌊x / c⌋₊ (x - ⌊x / c⌋₊ * c)
    rw [nsmul_eq_mul, sub_add_cancel] at hx'
    rw [hx']
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' ρ hn)
      (hB _ ⟨by linarith, by linarith⟩) (norm_nonneg _) (by positivity))
  have ht : Tendsto (fun x : ℝ ↦ ‖ρ‖ ^ ⌊x / c⌋₊ * B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ρ) hρ).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hc))).mul_const B
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨c, hle⟩) ht

/-- A function `f : ℝ → 𝕜` with a multiplier of norm greater than one under a nonnegative
translation, `f (x + c) = ρ f x` with `‖ρ‖ > 1` and `c ≥ 0`, is unbounded at `+∞` unless it
vanishes. -/
theorem not_isBoundedUnder_atTop_of_forall_add_eq_mul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {f : ℝ → 𝕜} {c : ℝ} {ρ : 𝕜} (h : ∀ x, f (x + c) = ρ * f x) (hρ : 1 < ‖ρ‖) (hc : 0 ≤ c)
    (hf : f ≠ 0) : ¬ IsBoundedUnder (· ≤ ·) atTop fun x ↦ ‖f x‖ := by
  rcases hc.eq_or_lt with rfl | hc
  · -- for `c = 0`, `‖f x‖ = ‖ρ‖ ‖f x‖` forces `f x = 0`
    refine absurd (funext fun x ↦ norm_eq_zero.1 ?_) hf
    have hx := congrArg norm (h x)
    rw [add_zero, norm_mul] at hx
    nlinarith [norm_nonneg (f x)]
  -- for `c > 0`, `‖f (x₀ + n c)‖ = ‖ρ‖ⁿ ‖f x₀‖` is unbounded at any `x₀` with `f x₀ ≠ 0`
  rintro ⟨C, hC⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 (eventually_map.1 hC)
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf
  have h₁ : Tendsto (fun n : ℕ ↦ x₀ + n • c) atTop atTop := by
    simpa only [nsmul_eq_mul] using
      tendsto_atTop_add_const_left _ x₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  have h₂ : Tendsto (fun n : ℕ ↦ ‖ρ‖ ^ n * ‖f x₀‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const (norm_pos_iff.2 hx₀)
  obtain ⟨n, hn₁, hn₂⟩ := ((h₁.eventually_ge_atTop X).and (h₂.eventually_gt_atTop C)).exists
  have hle := hX _ hn₁
  rw [apply_add_nsmul_eq_pow_mul h, norm_mul, norm_pow] at hle
  exact hle.not_gt hn₂

/-- A function `f` into `ℝ` or `ℂ` with `f (x + c) = s f x + a P x`, where `P (x + c) = s P x`,
`‖s‖ = 1`, `a ≠ 0` and `P ≠ 0`, is unbounded: `f (x + (n + 1) c) - sⁿ⁺¹ f x = (n + 1) sⁿ a P x`
grows linearly in `n` at any `x` with `P x ≠ 0`. -/
theorem not_isBounded_range_of_forall_add_eq_mul_add {A 𝕜 : Type*} [AddMonoid A] [RCLike 𝕜]
    {f P : A → 𝕜} {c : A} {s a : 𝕜} (hP : ∀ x, P (x + c) = s * P x)
    (hf : ∀ x, f (x + c) = s * f x + a * P x) (hs : ‖s‖ = 1) (ha : a ≠ 0) (hP0 : P ≠ 0) :
    ¬ Bornology.IsBounded (range f) := by
  rintro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hP0
  have hK : 0 < ‖a‖ * ‖P x₀‖ := mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hx₀)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / (‖a‖ * ‖P x₀‖))
  rw [div_lt_iff₀ hK] at hn
  have hit := apply_add_succ_nsmul_eq_pow_mul_add hP hf n x₀
  rw [← sub_eq_iff_eq_add'] at hit
  have hle := norm_sub_le (f (x₀ + (n + 1) • c)) (s ^ (n + 1) * f x₀)
  simp only [hit, norm_mul, norm_pow, hs, one_pow, one_mul, mul_one, RCLike.norm_natCast] at hle
  have h₁ := hC _ ⟨x₀ + (n + 1) • c, rfl⟩
  have h₂ := hC _ ⟨x₀, rfl⟩
  push_cast at hle
  linarith

/-- Two `1`-periodic functions on `ℝ` which agree on `[0, 1]` are equal. -/
theorem Periodic.eq_of_forall_unitInterval {X : Type*} {f g : ℝ → X} (hf : Periodic f 1)
    (hg : Periodic g 1) (h : ∀ t : unitInterval, f t = g t) : f = g :=
  hf.eq_of_eqOn_Ico hg one_pos 0 fun t ht ↦ h ⟨t, ht.1, by linarith [ht.2]⟩

end Function

namespace TauCeti

open Function

variable {α : Type*} {l : Filter α}

/-- **Limits of maps periodic in an angular variable.** Let `f : α × ℝ → X` be periodic of a
period `c > 0` in the real variable. If at every angle `t ∈ [0, c]` it converges along `l`, within
`[0, c]`, to `L t` for a `c`-periodic `L`, then it converges along `l` at every angle `t ∈ ℝ`,
without restriction. -/
theorem tendsto_prod_nhds_of_periodic_of_tendsto_nhdsWithin_Icc {X : Type*} [TopologicalSpace X]
    {c : ℝ} (hc : 0 < c) {f : α × ℝ → X} (hf : ∀ a, Periodic (fun t ↦ f (a, t)) c) {L : ℝ → X}
    (hL : Periodic L c) (h : ∀ t ∈ Icc (0 : ℝ) c, Tendsto f (l ×ˢ 𝓝[Icc 0 c] t) (𝓝 (L t)))
    (t : ℝ) : Tendsto f (l ×ˢ 𝓝 t) (𝓝 (L t)) := by
  -- Translating the angle by a multiple of the period changes neither `f` nor `L`.
  have hshift (k : ℤ) {g g' : Filter ℝ} {y : X} (hg : Tendsto (· + k • c) g g')
      (hy : Tendsto f (l ×ˢ g') (𝓝 y)) : Tendsto f (l ×ˢ g) (𝓝 y) :=
    (hy.comp (tendsto_id.prodMap hg)).congr fun ⟨a, s⟩ ↦ (hf a).zsmul k s
  -- First at the angles in `[0, c)`; at `0`, the angles below `0` are read near `c`.
  have hIco : ∀ t ∈ Ico (0 : ℝ) c, Tendsto f (l ×ˢ 𝓝 t) (𝓝 (L t)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [← nhdsLE_sup_nhdsGE, prod_sup, ← nhdsWithin_Icc_eq_nhdsGE hc]
      refine Tendsto.sup ?_ (h 0 ⟨le_rfl, hc.le⟩)
      have hc' := h c ⟨hc.le, le_rfl⟩
      rw [nhdsWithin_Icc_eq_nhdsLE hc, show L c = L 0 by simpa using hL 0] at hc'
      refine hshift 1 (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_) hc'
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).add_const c).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    · rw [← nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0 ht.2)]
      exact h t (Ico_subset_Icc_self ht)
  -- Then at every angle, by translating it into `[0, c)`.
  have hfr := hIco (toIcoMod hc 0 t) (toIcoMod_mem_Ico' hc t)
  rw [← self_sub_toIcoDiv_zsmul, hL.sub_zsmul_eq] at hfr
  refine hshift (-toIcoDiv hc 0 t) ?_ hfr
  simpa only [id, neg_zsmul, ← sub_eq_add_neg] using
    (tendsto_id (x := 𝓝 t)).sub_const (toIcoDiv hc 0 t • c)

/-- **Estimates in an angular variable.** Let `p a t` be a property of `a : α` and of an angle
`t : ℝ` which is periodic of a period `c > 0` in `t`. If eventually along `l` it holds at every
angle `t ∈ [0, c]`, then eventually along `l` it holds at every angle `t ∈ ℝ`. The property is
curried, so that it can be read off a hypothesis `h` such as an estimate `‖f (a, t) - g t‖ ≤ b a`.
-/
theorem eventually_forall_of_periodic_of_forall_mem_Icc {c : ℝ} (hc : 0 < c)
    {p : α → ℝ → Prop} (hp : ∀ a, Periodic (p a) c)
    (h : ∀ᶠ a in l, ∀ t ∈ Icc (0 : ℝ) c, p a t) : ∀ᶠ a in l, ∀ t, p a t :=
  h.mono fun a ha t ↦ by
    obtain ⟨s, hs, hts⟩ := (hp a).exists_mem_Ico₀ hc t
    exact hts ▸ ha s (Ico_subset_Icc_self hs)

/-- **Uniformity in an angular variable.** Let `p` be a property of the points `(a, t)` of
`α × ℝ` which is periodic of a period `c > 0` in `t`. If for every `t ∈ [0, c]` it holds near
`(a, t)` as `a` runs along `l`, then eventually along `l` it holds at all angles `t` at once. -/
theorem eventually_forall_of_periodic_of_forall_eventually_prod_nhds {c : ℝ} (hc : 0 < c)
    {p : α × ℝ → Prop} (hp : ∀ a, Periodic (fun t ↦ p (a, t)) c)
    (h : ∀ t ∈ Icc (0 : ℝ) c, ∀ᶠ z in l ×ˢ 𝓝 t, p z) : ∀ᶠ a in l, ∀ t, p (a, t) := by
  have hK : ∀ᶠ z in l ×ˢ 𝓟 (Icc (0 : ℝ) c), p z :=
    prod_mono le_rfl principal_le_nhdsSet (isCompact_Icc.mem_prod_nhdsSet_of_forall h)
  exact eventually_forall_of_periodic_of_forall_mem_Icc hc hp (eventually_prod_principal_iff.1 hK)

/-- **Uniform closeness to the graph of a limit.** Let `f : α × ℝ → X` be periodic of a period
`c > 0` in the real variable. If at every angle `t ∈ [0, c]` it converges along `l`, within
`[0, c]`, to `L t`, then eventually along `l` the points `(t, f (a, t))` of `AddCircle c × X` lie in
any given open set `W` containing the points `(t, L t)`, `t ∈ [0, c]`, for all angles `t ∈ ℝ` at
once. -/
theorem eventually_forall_mem_of_periodic_of_tendsto_nhdsWithin_Icc {X : Type*}
    [TopologicalSpace X] {c : ℝ} (hc : 0 < c) {f : α × ℝ → X}
    (hf : ∀ a, Periodic (fun t ↦ f (a, t)) c) {L : ℝ → X}
    (h : ∀ t ∈ Icc (0 : ℝ) c, Tendsto f (l ×ˢ 𝓝[Icc 0 c] t) (𝓝 (L t)))
    {W : Set (AddCircle c × X)} (hW : IsOpen W)
    (hLW : ∀ t ∈ Icc (0 : ℝ) c, ((t : AddCircle c), L t) ∈ W) :
    ∀ᶠ a in l, ∀ t : ℝ, ((t : AddCircle c), f (a, t)) ∈ W := by
  have hK := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhdsWithin
    (f := fun a (t : ℝ) ↦ ((t : AddCircle c), f (a, t)))
    (g := fun t : ℝ ↦ ((t : AddCircle c), L t)) hW
    (fun t ht ↦ (((AddCircle.continuous_mk' c).tendsto t).comp
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds (h t ht)) hLW
  filter_upwards [hK] with a ha t
  -- Both coordinates have period `c` in the angle, so the angle can be taken in `[0, c)`.
  have hper : Periodic (fun t : ℝ ↦ ((t : AddCircle c), f (a, t))) c :=
    fun t ↦ Prod.ext (AddCircle.coe_add_period c t) (hf a t)
  obtain ⟨s, hs, hts⟩ := hper.exists_mem_Ico₀ hc t
  exact hts ▸ ha s (Ico_subset_Icc_self hs)

end TauCeti
