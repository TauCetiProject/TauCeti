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
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Algebra.Ring.Periodic

/-!
# Bounds and uniform continuity of continuous periodic functions on the real line

A family `f t x`, periodic in the real parameter `t` with a nonzero period and jointly continuous
in `(t, x)` with `x` in a compact space, is bounded
(`Function.Periodic.exists_bound_of_continuous_uncurry`). This is the parametrised version of
Mathlib's `Function.Periodic.isBounded_of_continuous`; time-periodic Hamiltonians on a compact
manifold are the basic example. Its unparametrised case is that a continuous periodic function
`f : ℝ → E` with nonzero period is bounded in norm (`Function.Periodic.exists_forall_norm_le`).

A continuous periodic function on the real line with nonzero period, valued in a uniform space,
is moreover uniformly continuous (`Function.Periodic.uniformContinuous_of_continuous`). For
instance, the Riemann sums of a continuous function of period one converge uniformly to its
integral over a period.

A function `f` into a normed division ring with a multiplier under translation,
`f (x + c) = ρ f x`, is bounded when `‖ρ‖ = 1`, provided it is continuous on `ℝ` and `c ≠ 0`
(`Function.isBounded_range_of_forall_add_eq_mul`), and unbounded when `‖ρ‖ ≠ 1`, unless it
vanishes (`Function.not_isBounded_range_of_forall_add_eq_mul`). These are the two behaviours
of the Floquet solutions of a linear differential equation with periodic coefficients. A function
`f` into `ℝ` or `ℂ` with `f (x + c) = s f x + a P x`, where `P (x + c) = s P x`, `‖s‖ = 1`, `a ≠ 0`
and `P ≠ 0`, grows linearly and is unbounded
(`Function.not_isBounded_range_of_forall_add_eq_mul_add`); this is the behaviour of the
non-Floquet solutions when the multiplier is repeated.
-/

public section

open Set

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

/-- A continuous periodic function `f : ℝ → α` with nonzero period, valued in a uniform space, is
uniformly continuous. -/
theorem Periodic.uniformContinuous_of_continuous {α : Type*} [UniformSpace α] {f : ℝ → α}
    {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : UniformContinuous f := by
  -- A positive period of `f`.
  have hp' : Periodic f |c| := by
    rcases abs_choice c with h | h <;> rw [h]
    exacts [hp, hp.neg]
  have : Fact (0 < |c|) := ⟨abs_pos.2 hc⟩
  -- `f` factors through the compact circle `AddCircle |c|`, where it is uniformly continuous by
  -- the Heine–Cantor theorem, and the covering map `ℝ → AddCircle |c|` is uniformly continuous.
  have hl : Continuous hp'.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples |c|)).continuous_iff.2 hf
  have hmk : UniformContinuous ((↑) : ℝ → AddCircle |c|) :=
    uniformContinuous_of_continuousAt_zero (QuotientAddGroup.mk' (AddSubgroup.zmultiples |c|))
      continuous_quot_mk.continuousAt
  exact funext hp'.lift_coe ▸ (CompactSpace.uniformContinuous_of_continuous hl).comp hmk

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

end Function
