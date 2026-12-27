/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Restriction of functions on relative period annuli is injective

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`). This file proves an identity theorem: a function on
this annulus that vanishes on one circle inside it is zero. So restriction to any smaller annulus is
injective, and the rings of functions on a decreasing family of annuli form an increasing union.

For `x` in `B_[r,s]` and `t` in `[r, s]` let `|x|_t` be the norm of the restriction of `x` to the
circle with exponent `t`. The function `t ↦ |x|_t` is log-convex and continuous, because this holds
on bounded vectors and passes to the completion. If `|x|_t = 0`, then log-convexity gives
`|x|_u = 0` at all exponents other than the endpoints, and continuity gives it at the endpoints. The
coefficient algebra need not be a field, and its seminorm need not be multiplicative.

## Main results

* `TauCeti.RamifiedWittVector.norm_intervalRingRestrict_le_rpow_mul_rpow`: `|x|_t` is log-convex in
  `t`, the Hadamard three circles theorem for `B_[r,s]`.
* `TauCeti.RamifiedWittVector.continuous_norm_intervalRingRestrict`: `|x|_t` is continuous in `t`.
* `TauCeti.RamifiedWittVector.norm_eq_max_norm_intervalRingRestrict_self`: the norm of `B_[r,s]` is
  the maximum of the norms on the two boundary circles.
* `TauCeti.RamifiedWittVector.intervalRingRestrict_injective`: restriction to a smaller annulus is
  injective.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.1, for the rings.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace Set

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r} {hs : 0 < s}

local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "L" => IntervalLocalization hpow hπ hc hr hs
local notation "B" => IntervalRing hpow hπ hc hr hs

/-- The norm of a fraction of bounded vectors on the circle with exponent `t`. -/
private theorem norm_restrict_mk' {t : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (x : Wᵇ) (n : ℕ) :
    ‖intervalRingRestrict hpow hπ hc hr hs h₁ le_rfl h₂
      (IsLocalization.mk' L x (⟨algebraMap O Wᵇ π ^ n, n, rfl⟩ : Submonoid.powers _) : L)‖ =
      gaussNorm f c t (x : W A) / c ^ n := by
  rw [intervalRingRestrict_coe_mk', Completion.norm_coe, IntervalLocalization.norm_mk', max_self]

/-- **The three circles theorem for `B_[r,s]`**: the norm on the circle with exponent `t` is
log-convex in `t`. -/
theorem norm_intervalRingRestrict_le_rpow_mul_rpow {t u v a b : ℝ} (hrt : r ≤ t) (hts : t ≤ s)
    (hru : r ≤ u) (hus : u ≤ s) (hrv : r ≤ v) (hvs : v ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : a * u + b * v = t) (x : B) :
    ‖intervalRingRestrict hpow hπ hc hr hs hrt le_rfl hts x‖ ≤
      ‖intervalRingRestrict hpow hπ hc hr hs hru le_rfl hus x‖ ^ a *
        ‖intervalRingRestrict hpow hπ hc hr hs hrv le_rfl hvs x‖ ^ b := by
  subst ht
  induction x using Completion.induction_on with
  | hp =>
    refine isClosed_le (by fun_prop) (.mul ?_ ?_)
    · exact .rpow_const (by fun_prop) fun _ ↦ .inr ha
    · exact .rpow_const (by fun_prop) fun _ ↦ .inr hb
  | ih x =>
    obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
    have hbdd {ρ : ℝ} (hρ : 0 < ρ) := hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ x.property
      hc.1.le hc.2.le hρ.le
    have hcn : 0 < c ^ n := pow_pos hc.1 n
    have hu := gaussNorm_nonneg (c := c) (ρ := u) (apply_nonneg f) (x : W A)
    have hv := gaussNorm_nonneg (c := c) (ρ := v) (apply_nonneg f) (x : W A)
    simp only [norm_restrict_mk']
    rw [Real.div_rpow hu hcn.le, Real.div_rpow hv hcn.le, div_mul_div_comm,
      ← Real.rpow_add hcn, hab, Real.rpow_one]
    gcongr
    exact gaussNorm_le_rpow_mul_rpow_of_add_eq_one (apply_nonneg f) hc.1.le (hr.le.trans hru)
      (hr.le.trans hrv) ha hb hab (hbdd (hr.trans_le hru)) (hbdd (hr.trans_le hrv))

/-- The norm on the circle with exponent `t` is continuous in `t`. -/
theorem continuous_norm_intervalRingRestrict (x : B) :
    Continuous fun t : Icc r s ↦
      ‖intervalRingRestrict hpow hπ hc hr hs t.property.1 le_rfl t.property.2 x‖ := by
  refine continuous_of_uniform_approx_of_continuous fun U hU ↦ ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x ε hε
  refine ⟨fun t ↦
    ‖intervalRingRestrict hpow hπ hc hr hs t.property.1 le_rfl t.property.2 (y : B)‖,
    ?_, fun t ↦ hU ?_⟩
  · obtain ⟨y, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) y
    simp only [norm_restrict_mk']
    have hconv := convexOn_gaussNorm (apply_nonneg f) fun ρ hρ ↦
      hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ y.property hc.1.le hc.2.le (le_of_lt hρ)
    exact ((hconv.continuousOn isOpen_Ioi).comp_continuous continuous_subtypeVal
      fun t ↦ hr.trans_le t.property.1).div_const _
  · refine (dist_norm_norm_le _ _).trans_lt ?_
    rw [← map_sub]
    exact (norm_intervalRingRestrict_le ..).trans_lt (by rwa [← dist_eq_norm])

/-- **The norm of `B_[r,s]` is the maximum of the norms at the two boundary circles.** -/
theorem norm_eq_max_norm_intervalRingRestrict_self (hrs : r ≤ s) (x : B) :
    ‖x‖ = max ‖intervalRingRestrict hpow hπ hc hr hs le_rfl le_rfl hrs x‖
      ‖intervalRingRestrict hpow hπ hc hr hs hrs le_rfl le_rfl x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
    rw [norm_restrict_mk', norm_restrict_mk', Completion.norm_coe, IntervalLocalization.norm_mk',
      max_div_div_right (pow_pos hc.1 n).le]

/-- **The identity theorem for relative period annuli**: a function on the annulus with exponents in
`[r, s]` that vanishes on the circle with exponent `t ∈ [r, s]` is zero. -/
theorem eq_zero_of_intervalRingRestrict_self_eq_zero {t : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) {x : B}
    (hx : intervalRingRestrict hpow hπ hc hr hs h₁ le_rfl h₂ x = 0) : x = 0 := by
  have hrs := h₁.trans h₂
  -- For `u ∈ [r, s]` the norm vanishes on the half-open segment from `t` to `u`, hence at `u`.
  have key (u : Icc r s) :
      ‖intervalRingRestrict hpow hπ hc hr hs u.property.1 le_rfl u.property.2 x‖ = 0 := by
    let γ (b : unitInterval) : Icc r s := ⟨(1 - b : ℝ) * u + b * t,
      convex_Icc r s u.property ⟨h₁, h₂⟩ (sub_nonneg.2 b.property.2) b.property.1
        (sub_add_cancel _ _)⟩
    have hγ : Continuous γ := by fun_prop
    have hγ0 : γ 0 = u := by ext; simp [γ]
    have hcont := (continuous_norm_intervalRingRestrict x).comp hγ
    have hzero : EqOn (fun b ↦ ‖intervalRingRestrict hpow hπ hc hr hs (γ b).property.1 le_rfl
        (γ b).property.2 x‖) (fun _ ↦ 0) {0}ᶜ := fun b hb ↦ by
      refine le_antisymm ((norm_intervalRingRestrict_le_rpow_mul_rpow _ _ u.property.1 u.property.2
        h₁ h₂ (sub_nonneg.2 b.property.2) b.property.1 (sub_add_cancel _ _) rfl x).trans_eq ?_)
          (norm_nonneg _)
      rw [hx, norm_zero, Real.zero_rpow (by simpa using hb), mul_zero]
    exact (congrArg (fun u : Icc r s ↦
      ‖intervalRingRestrict hpow hπ hc hr hs u.property.1 le_rfl u.property.2 x‖) hγ0).symm.trans
        (congrFun (hcont.ext_on (dense_compl_singleton 0) continuous_const hzero) 0)
  rw [← norm_eq_zero, norm_eq_max_norm_intervalRingRestrict_self hrs, key ⟨r, le_rfl, hrs⟩,
    key ⟨s, hrs, le_rfl⟩, max_self]

/-- **Restriction to a smaller annulus is injective.** -/
theorem intervalRingRestrict_injective {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s) :
    Function.Injective (intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦
    eq_zero_of_intervalRingRestrict_self_eq_zero h₁ (h₁₂.trans h₂) <| by
      rw [← intervalRingRestrict_intervalRingRestrict h₁ h₁₂ h₂ le_rfl le_rfl h₁₂, hx, map_zero]

end TauCeti.RamifiedWittVector
