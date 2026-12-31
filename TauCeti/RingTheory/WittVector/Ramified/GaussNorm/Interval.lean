/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Gauss norms on ramified Witt vectors for a compact interval of exponents

The Gauss norms `|x|_ρ` of a ramified Witt vector `x` are log-convex in the exponent `ρ`
(`gaussNorm_le_rpow_mul_rpow_of_add_eq_one`, a form of the Hadamard three circles theorem). So on a
compact interval `[r, s] ⊂ (0, ∞)` the supremum of the norms `|x|_ρ` is attained at an endpoint:

```text
sup_{r ≤ ρ ≤ s} |x|_ρ = max (|x|_r, |x|_s).
```

This file bundles the maximum of the endpoint norms as a nonarchimedean ring seminorm on the
subalgebra where both are finite. This is the norm for the period annulus with exponents in
`[r, s]`. The endpoints are exponents, not radii: if `π` has value `c < 1`, the exponent `ρ` has
radius `c ^ (1 / ρ)` (see `TauCeti.RingTheory.WittVector.Ramified.GaussNorm.PTypical`), so the radii
of this annulus lie between `c ^ (1 / r)` and `c ^ (1 / s)`. A smaller interval gives a larger
subalgebra and a smaller seminorm, so restriction to a smaller annulus is contractive. The Frobenius
is contractive from the seminorm for `[q r, q s]` to the one for `[r, s]`, and isometric if `f` is
power-multiplicative.

## Main definitions

* `TauCeti.RamifiedWittVector.gaussSubalgebraIcc`: the ramified Witt vectors whose Gauss norms for
  both endpoints of `[r, s]`, equivalently for all exponents in `[r, s]`, are finite.
* `TauCeti.RamifiedWittVector.gaussSeminormIcc`: the maximum of the endpoint norms.
* `TauCeti.RamifiedWittVector.gaussFrobeniusIcc`: the Frobenius from the subalgebra for
  `[q r, q s]` to the one for `[r, s]`.

## Main results

* `TauCeti.RamifiedWittVector.gaussNorm_le_rpow_mul_rpow_of_add_eq_one`: log-convexity in the
  exponent; `TauCeti.RamifiedWittVector.gaussNorm_le_rpow_div_of_exponent_le`: the resulting bound
  `|x|_s ≤ |x|_r ^ (s / r)` for `0 ≤ s ≤ r`.
* `TauCeti.RamifiedWittVector.convexOn_gaussNorm`: convexity in the exponent, and hence continuity
  on open sets of exponents.
* `TauCeti.RamifiedWittVector.HasGaussNorm.of_exponent_le`,
  `TauCeti.RamifiedWittVector.HasGaussNorm.gaussTerm_le_rpow_mul_rpow_pow`: if the Gauss norm
  for the exponent `σ` is finite, so are those for the exponents in `[0, σ]`, and their terms have a
  geometric bound.
* `TauCeti.RamifiedWittVector.HasGaussNorm.gaussNorm_le_max_of_forall_gaussTerm_le`: a bound for the
  Gauss norm that uses a bound for finitely many coordinates and a larger exponent for the others.
* `TauCeti.RamifiedWittVector.exists_add_eq_forall_gaussTerm_le`: every vector is the sum of one
  that is controlled at smaller exponents and one that is controlled at larger exponents. The
  threshold `δ` between the coordinates of the two parts can be chosen.
* `TauCeti.RamifiedWittVector.isGreatest_gaussSeminormIcc`: the seminorm for `[r, s]` is the
  largest of the Gauss norms for the exponents in `[r, s]`.
* `TauCeti.RamifiedWittVector.gaussSeminormIcc_inclusion_le`: restriction to a smaller interval is
  contractive.
* `TauCeti.RamifiedWittVector.gaussSeminormIcc_gaussFrobeniusIcc_le`,
  `TauCeti.RamifiedWittVector.gaussSeminormIcc_gaussFrobeniusIcc`: the Frobenius is contractive, and
  isometric for power-multiplicative `f`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.1 and §5.2. Lemma 5.2.9 there splits by the size of the coordinates.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-! ### Log-convexity in the exponent -/

section Convexity

variable {f : A → ℝ} {c ρ r s : ℝ} {x : RamifiedWittVector π A}

/-- The terms of the Gauss norm are log-convex in the exponent; they are even log-affine. -/
theorem gaussTerm_eq_rpow_mul_rpow_of_add_eq_one (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs : 0 ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : W A) (n : ℕ) :
    gaussTerm f c (a * r + b * s) x n = gaussTerm f c r x n ^ a * gaussTerm f c s x n ^ b := by
  have hcn : 0 ≤ c ^ n := pow_nonneg hc n
  have h0 := hf (x.coeff n)
  have hexp (t : ℝ) : (a * r + b * s) / t = r / t * a + s / t * b := by ring
  have hc_split : (c ^ n) ^ a * (c ^ n) ^ b = c ^ n := by
    rw [← Real.rpow_add_of_nonneg hcn ha hb, hab, Real.rpow_one]
  simp only [gaussTerm_def]
  rw [hexp, Real.rpow_add_of_nonneg h0 (by positivity) (by positivity), Real.rpow_mul h0,
    Real.rpow_mul h0, Real.mul_rpow (by positivity) hcn, Real.mul_rpow (by positivity) hcn,
    mul_mul_mul_comm, hc_split]

/-- **Log-convexity of the Gauss norm in the exponent**, the analogue of the Hadamard three circles
theorem: `|x|_{a r + b s} ≤ |x|_r ^ a |x|_s ^ b` for `a + b = 1`. -/
theorem gaussNorm_le_rpow_mul_rpow_of_add_eq_one (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs : 0 ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hxr : HasGaussNorm f c r x) (hxs : HasGaussNorm f c s x) :
    gaussNorm f c (a * r + b * s) x ≤ gaussNorm f c r x ^ a * gaussNorm f c s x ^ b := by
  refine gaussNorm_le fun n ↦ ?_
  rw [gaussTerm_eq_rpow_mul_rpow_of_add_eq_one hf hc hr hs ha hb hab]
  have := gaussTerm_nonneg (ρ := r) hf hc x n
  have := gaussTerm_nonneg (ρ := s) hf hc x n
  have := gaussNorm_nonneg (c := c) (ρ := r) hf x
  gcongr
  exacts [hxr.gaussTerm_le n, hxs.gaussTerm_le n]

/-- **For smaller exponents, a finite Gauss norm with `c ≤ 1` is controlled by the one with exponent
`r`**: `|x|_s ≤ |x|_r ^ (s / r)` for `0 ≤ s ≤ r`. This is log-convexity between the exponents `0`
and `r`. -/
theorem gaussNorm_le_rpow_div_of_exponent_le (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hx : HasGaussNorm f c r x) :
    gaussNorm f c s x ≤ gaussNorm f c r x ^ (s / r) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [gaussNorm_eq_of_eq_zero hf hc hc1 (.inr rfl)]
  have hr := hs.trans_le hsr
  have h := gaussNorm_le_rpow_mul_rpow_of_add_eq_one hf hc hr.le le_rfl (a := s / r)
    (b := 1 - s / r) (by positivity) (sub_nonneg.2 ((div_le_one hr).2 hsr)) (by ring) hx
    (hasGaussNorm_of_eq_zero hf hc hc1 (.inr rfl) x)
  simpa [gaussNorm_eq_of_eq_zero hf hc hc1 (.inr rfl), hr.ne'] using h

private theorem gaussTerm_le_max_of_mem_Icc (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hρ : ρ ∈ Icc r s) (hxr : HasGaussNorm f c r x) (hxs : HasGaussNorm f c s x) (n : ℕ) :
    gaussTerm f c ρ x n ≤ max (gaussNorm f c r x) (gaussNorm f c s x) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := segment_eq_Icc (hρ.1.trans hρ.2) ▸ hρ
  have hM : 0 ≤ max (gaussNorm f c r x) (gaussNorm f c s x) :=
    le_max_of_le_left (gaussNorm_nonneg hf x)
  have := gaussTerm_nonneg (ρ := r) hf hc x n
  have := gaussTerm_nonneg (ρ := s) hf hc x n
  calc gaussTerm f c (a * r + b * s) x n
      = gaussTerm f c r x n ^ a * gaussTerm f c s x n ^ b :=
        gaussTerm_eq_rpow_mul_rpow_of_add_eq_one hf hc hr (hr.trans (hρ.1.trans hρ.2)) ha hb hab
          x n
    _ ≤ max (gaussNorm f c r x) (gaussNorm f c s x) ^ a *
          max (gaussNorm f c r x) (gaussNorm f c s x) ^ b := by
        gcongr
        exacts [le_max_of_le_left (hxr.gaussTerm_le n), le_max_of_le_right (hxs.gaussTerm_le n)]
    _ = max (gaussNorm f c r x) (gaussNorm f c s x) := by
        rw [← Real.rpow_add_of_nonneg hM ha hb, hab, Real.rpow_one]

/-- If the Gauss norms of `x` for the exponents `r` and `s` are finite, so are those for the
exponents in between. -/
theorem HasGaussNorm.of_mem_Icc (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hr : 0 ≤ r) (hρ : ρ ∈ Icc r s)
    (hxr : HasGaussNorm f c r x) (hxs : HasGaussNorm f c s x) : HasGaussNorm f c ρ x :=
  .of_forall_le (gaussTerm_le_max_of_mem_Icc hf hc hr hρ hxr hxs)

/-- The Gauss norm for an exponent in `[r, s]` is at most the maximum of those for `r` and `s`. -/
theorem gaussNorm_le_max_of_mem_Icc (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hρ : ρ ∈ Icc r s) (hxr : HasGaussNorm f c r x) (hxs : HasGaussNorm f c s x) :
    gaussNorm f c ρ x ≤ max (gaussNorm f c r x) (gaussNorm f c s x) :=
  gaussNorm_le (gaussTerm_le_max_of_mem_Icc hf hc hr hρ hxr hxs)

/-- For `0 ≤ c ≤ 1`, if `|x|_σ` is finite, so is `|x|_ρ` for all exponents `ρ ∈ [0, σ]`. -/
theorem HasGaussNorm.of_exponent_le {σ : ℝ} (h : HasGaussNorm f c σ x) (hf : ∀ a, 0 ≤ f a)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) : HasGaussNorm f c ρ x :=
  .of_mem_Icc hf hc le_rfl ⟨hρ, hρσ⟩ (hasGaussNorm_of_eq_zero hf hc hc1 (.inr rfl) x) h

/-- **A geometric bound for the terms below a finite exponent**: if `|x|_σ` is finite, the `n`-th
term for the exponent `t σ`, with `0 ≤ t ≤ 1`, is at most `|x|_σ ^ t (c ^ (1 - t)) ^ n`. If `c < 1`
and `t < 1`, the terms therefore decay geometrically. -/
theorem HasGaussNorm.gaussTerm_le_rpow_mul_rpow_pow {σ : ℝ} (h : HasGaussNorm f c σ x)
    (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hσ : 0 ≤ σ) {t : ℝ} (ht : t ∈ Icc 0 1) (n : ℕ) :
    gaussTerm f c (t * σ) x n ≤ gaussNorm f c σ x ^ t * (c ^ (1 - t)) ^ n := by
  have key := gaussTerm_eq_rpow_mul_rpow_of_add_eq_one hf hc le_rfl hσ (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t) x n
  rw [mul_zero, zero_add] at key
  have h0 : gaussTerm f c 0 x n = c ^ n := by simp [gaussTerm_def]
  rw [key, h0, ← Real.rpow_pow_comm hc, mul_comm]
  have := gaussTerm_nonneg hf hc x (ρ := σ) n
  gcongr
  exacts [ht.1, h.gaussTerm_le n]

/-- **A bound for the Gauss norm from finitely many coordinates.** Let `0 ≤ s ≤ ρ ≤ σ` and
`0 ≤ c ≤ 1`, and let `|x|_σ` be finite. If `f(xₙ) ^ (1 / qⁿ) ≤ δ` for `n ≤ N`, then `|x|_ρ` is at
most the maximum of `δ ^ (ρ - s) |x|_s`, which bounds the terms with `n ≤ N`, and
`|x|_σ ^ (ρ / σ) (c ^ (1 - ρ / σ)) ^ N`, which bounds the others. -/
theorem HasGaussNorm.gaussNorm_le_max_of_forall_gaussTerm_le {σ δ : ℝ} {N : ℕ}
    (h : HasGaussNorm f c σ x) (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s)
    (hsρ : s ≤ ρ) (hρσ : ρ ≤ σ) (hδ : ∀ n ≤ N, gaussTerm f 1 1 x n ≤ δ) :
    gaussNorm f c ρ x ≤ max (δ ^ (ρ - s) * gaussNorm f c s x)
      (gaussNorm f c σ x ^ (ρ / σ) * (c ^ (1 - ρ / σ)) ^ N) := by
  have hρ := hs.trans hsρ
  refine gaussNorm_le fun n ↦ ?_
  rcases le_or_gt n N with hn | hn
  · have ht := gaussTerm_nonneg (ρ := 1) hf zero_le_one x n
    have hxs := (h.of_exponent_le hf hc hc1 hs (hsρ.trans hρσ)).gaussTerm_le n
    refine le_max_of_le_left ?_
    calc gaussTerm f c ρ x n = gaussTerm f 1 1 x n ^ (ρ - s) * gaussTerm f c s x n := by
          rw [gaussTerm_eq_rpow_mul_pow hf c ρ, gaussTerm_eq_rpow_mul_pow hf c s, ← mul_assoc,
            ← Real.rpow_add_of_nonneg ht (sub_nonneg.2 hsρ) hs, sub_add_cancel]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow ht (hδ n hn) (sub_nonneg.2 hsρ)) hxs
          (gaussTerm_nonneg hf hc x n) (Real.rpow_nonneg (ht.trans (hδ n hn)) _)
  · rcases (hρ.trans hρσ).eq_or_lt with rfl | hσ
    · -- All exponents are zero.
      obtain rfl := hρσ.antisymm hρ
      obtain rfl := hsρ.antisymm hs
      exact le_max_of_le_left (by simpa using h.gaussTerm_le n)
    have ht : ρ / σ ∈ Icc 0 1 := ⟨by positivity, (div_le_one hσ).2 hρσ⟩
    have hle := h.gaussTerm_le_rpow_mul_rpow_pow hf hc hσ.le ht n
    rw [div_mul_cancel₀ _ hσ.ne'] at hle
    refine le_max_of_le_right (hle.trans (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (gaussNorm_nonneg hf x) _)))
    exact pow_le_pow_of_le_one (Real.rpow_nonneg hc _)
      (Real.rpow_le_one hc hc1 (sub_nonneg.2 ht.2)) hn.le

/-- For `0 ≤ c ≤ 1` and `σ > 0`, if `|x|_σ` is finite and `x₀` has size zero, then `|x|_ρ` is at
most any given `ε > c` for some exponent `ρ ∈ (0, σ]`. -/
theorem HasGaussNorm.exists_gaussNorm_le_of_apply_coeff_zero_eq_zero {σ : ℝ}
    (h : HasGaussNorm f c σ x) (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 < σ)
    (hx : f (x.coeff 0) = 0) {ε : ℝ} (hε : c < ε) : ∃ ρ ∈ Ioc 0 σ, gaussNorm f c ρ x ≤ ε := by
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨σ, ⟨hσ, le_rfl⟩, ?_⟩
    rw [gaussNorm_eq_of_eq_zero hf le_rfl hc1 (.inl rfl), hx, Real.zero_rpow hσ.ne']
    exact hε.le
  -- For `ρ = t σ` with `t → 0`, the bound for the terms of index `n ≥ 1` tends to `cⁿ ≤ c`.
  set M := max (gaussNorm f c σ x) 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hlim : Tendsto (fun t : ℝ ↦ M ^ t * c ^ (1 - t)) (𝓝[>] 0) (𝓝 c) := by
    have : ContinuousAt (fun t : ℝ ↦ M ^ t * c ^ (1 - t)) 0 :=
      (Real.continuousAt_const_rpow hM.ne').mul
        ((Real.continuousAt_const_rpow hc.ne').comp (by fun_prop))
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htε, ht⟩ := ((hlim.eventually_le_const hε).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨t * σ, ⟨mul_pos ht.1 hσ, mul_le_of_le_one_left hσ.le ht.2⟩, gaussNorm_le fun n ↦ ?_⟩
  rcases n with _ | n
  · simpa [hx, Real.zero_rpow (mul_pos ht.1 hσ).ne'] using (hc.trans hε).le
  · refine (h.gaussTerm_le_rpow_mul_rpow_pow hf hc.le hσ.le ⟨ht.1.le, ht.2⟩ _).trans
      (le_trans ?_ htε)
    have hc' : c ^ (1 - t) ≤ 1 := Real.rpow_le_one hc.le hc1 (sub_nonneg.2 ht.2)
    have h0 := gaussNorm_nonneg (c := c) (ρ := σ) hf x
    gcongr
    · exact ht.1.le
    · exact le_max_left _ _
    · exact pow_le_of_le_one (Real.rpow_nonneg hc.le _) hc' n.succ_ne_zero

/-- **The Gauss norm is convex in the exponent** on every convex set `S` of exponents `ρ ≥ 0` for
which the Gauss norms of the vector are finite. The sign of `c` does not matter, because the terms
in which `c ^ n` is negative do not contribute to the supremum. In particular, the Gauss norm is
continuous in the exponent if `S` is open (`ConvexOn.continuousOn`). -/
theorem convexOn_gaussNorm {S : Set ℝ} (hS : Convex ℝ S) (hS0 : S ⊆ Ici 0) (hf : ∀ a, 0 ≤ f a)
    (hx : ∀ ρ ∈ S, HasGaussNorm f c ρ x) : ConvexOn ℝ S (gaussNorm f c · x) := by
  refine ⟨hS, fun r hr s hs a b ha hb hab ↦ gaussNorm_le fun n ↦ ?_⟩
  rcases lt_or_ge (c ^ n) 0 with hcn | hcn
  · have hG (ρ : ℝ) : 0 ≤ gaussNorm f c ρ x := gaussNorm_nonneg hf x
    rw [gaussTerm_def]
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hf _) _) hcn.le).trans
      (add_nonneg (smul_nonneg ha (hG r)) (smul_nonneg hb (hG s)))
  -- We may replace `c` by `|c|`. Then the terms are log-affine, hence convex.
  have habs (ρ : ℝ) : gaussTerm f c ρ x n = gaussTerm f |c| ρ x n := by
    rw [gaussTerm_def, gaussTerm_def, ← abs_pow, abs_of_nonneg hcn]
  calc gaussTerm f c (a • r + b • s) x n
      = gaussTerm f |c| r x n ^ a * gaussTerm f |c| s x n ^ b := by
        rw [habs, smul_eq_mul, smul_eq_mul]
        exact gaussTerm_eq_rpow_mul_rpow_of_add_eq_one hf (abs_nonneg c) (hS0 hr) (hS0 hs) ha hb
          hab x n
    _ ≤ a * gaussTerm f |c| r x n + b * gaussTerm f |c| s x n :=
        Real.geom_mean_le_arith_mean2_weighted ha hb (gaussTerm_nonneg hf (abs_nonneg c) x n)
          (gaussTerm_nonneg hf (abs_nonneg c) x n) hab
    _ ≤ a • gaussNorm f c r x + b • gaussNorm f c s x := by
        rw [← habs, ← habs, smul_eq_mul, smul_eq_mul]
        gcongr
        exacts [(hx r hr).gaussTerm_le n, (hx s hs).gaussTerm_le n]

end Convexity

/-! ### Splitting into parts for smaller and larger exponents -/

/-- **Splitting a ramified Witt vector into parts for smaller and larger exponents.** Let `δ > 0`.
Every `x` is a sum `u + v` such that for `0 < ρ ≤ σ` the terms of the Gauss norm of `u` for `ρ` are
at most `δ ^ (ρ - σ)` times those of `x` for `σ`, and the terms for `v` and `σ` are at most
`δ ^ (σ - ρ)` times those of `x` for `ρ`.

For `δ = 1`, a vector that is small on the circle with exponent `s` is the sum of one that is small
for all exponents at most `s` and one that is small for all exponents at least `s`. For `δ < 1`, the
second part decays exponentially as the exponent grows, at the cost of a constant factor in the
bound of the first part. -/
theorem exists_add_eq_forall_gaussTerm_le [Finite (ResidueField O)]
    [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)] [CommRing A]
    [Algebra O A] {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (hf0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ) (x : W A) :
    ∃ u v : W A, u + v = x ∧ ∀ {c ρ σ : ℝ}, 0 ≤ c → 0 < ρ → ρ ≤ σ → ∀ n,
      gaussTerm f c ρ u n ≤ δ ^ (ρ - σ) * gaussTerm f c σ x n ∧
        gaussTerm f c σ v n ≤ δ ^ (σ - ρ) * gaussTerm f c ρ x n := by
  classical
  -- `u` has the coordinates of `x` with `f(xₙ) ≥ δ ^ qⁿ`, and `v` has the others.
  refine ⟨mk fun n ↦ if δ ^ q ^ n ≤ f (x.coeff n) then x.coeff n else 0,
    mk fun n ↦ if δ ^ q ^ n ≤ f (x.coeff n) then 0 else x.coeff n, ?_,
    fun {c ρ σ} hc hρ hρσ n ↦ ?_⟩
  · ext n
    rw [coeff_add_of_disjoint _ _ fun n ↦ by simp only; split_ifs <;> simp]
    simp only
    split_ifs <;> simp
  · have hq : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (Nat.cast_pos.2 Nat.card_pos) n
    have hzero {τ : ℝ} (hτ : 0 < τ) : f 0 ^ (τ / (q : ℝ) ^ n) = 0 := by
      rw [hf0, Real.zero_rpow (by positivity)]
    have h0 := hf (x.coeff n)
    -- The factor is the power of the threshold `δ ^ qⁿ` for the difference of the exponents.
    have hδq (τ : ℝ) : δ ^ τ = (δ ^ q ^ n) ^ (τ / (q : ℝ) ^ n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Nat.cast_pow, mul_div_cancel₀ _ hq.ne']
    have hdiv : 0 ≤ (σ - ρ) / (q : ℝ) ^ n := div_nonneg (sub_nonneg.2 hρσ) hq.le
    simp only [gaussTerm_def, ← mul_assoc]
    constructor <;> gcongr ?_ * _ <;> split_ifs with h
    · have hx := (pow_pos hδ _).trans_le h
      rw [hδq, show ρ / (q : ℝ) ^ n = (ρ - σ) / (q : ℝ) ^ n + σ / (q : ℝ) ^ n by ring,
        Real.rpow_add hx]
      gcongr ?_ * _
      exact Real.rpow_le_rpow_of_nonpos (pow_pos hδ _) h (by rw [← neg_sub, neg_div]; linarith)
    · rw [hzero hρ]
      positivity
    · rw [hzero (hρ.trans_le hρσ)]
      positivity
    · rw [hδq, show σ / (q : ℝ) ^ n = (σ - ρ) / (q : ℝ) ^ n + ρ / (q : ℝ) ^ n by ring,
        Real.rpow_add_of_nonneg h0 hdiv (by positivity)]
      gcongr
      exact (not_le.1 h).le

/-! ### The seminorm for a compact interval -/

variable [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s r' s' : ℝ}
  {x : RamifiedWittVector π A}
  (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1)
  (hπ : algebraMap O A π = 0) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s)

/-- The `O`-subalgebra of the ramified Witt vectors `x` for which `|x|_r` and `|x|_s` are finite.
For `r ≤ s` these are the `x` with `|x|_ρ` finite for all `ρ ∈ [r, s]`
(`mem_gaussSubalgebraIcc_iff_forall`). -/
noncomputable def gaussSubalgebraIcc : Subalgebra O (W A) :=
  gaussSubalgebra (f := f) hf hO hπ hc hc1 hr ⊓ gaussSubalgebra (f := f) hf hO hπ hc hc1 hs

@[simp]
theorem mem_gaussSubalgebraIcc : x ∈ gaussSubalgebraIcc (f := f) hf hO hπ hc hc1 hr hs ↔
    HasGaussNorm f c r x ∧ HasGaussNorm f c s x := by
  simp [gaussSubalgebraIcc]

theorem mem_gaussSubalgebraIcc_iff_forall (hrs : r ≤ s) :
    x ∈ gaussSubalgebraIcc (f := f) hf hO hπ hc hc1 hr hs ↔
      ∀ ρ ∈ Icc r s, HasGaussNorm f c ρ x := by
  rw [mem_gaussSubalgebraIcc]
  exact ⟨fun h _ hρ ↦ .of_mem_Icc (apply_nonneg f) hc.le hr.le hρ h.1 h.2, fun h ↦
    ⟨h r (left_mem_Icc.2 hrs), h s (right_mem_Icc.2 hrs)⟩⟩

/-- For a one-point interval, the subalgebra is that of a single exponent. -/
@[simp]
theorem gaussSubalgebraIcc_self : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hr =
    gaussSubalgebra hf hO hπ hc hc1 hr :=
  inf_idem _

theorem gaussSubalgebraIcc_le_left : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs ≤
    gaussSubalgebra hf hO hπ hc hc1 hr :=
  inf_le_left

theorem gaussSubalgebraIcc_le_right : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs ≤
    gaussSubalgebra hf hO hπ hc hc1 hs :=
  inf_le_right

/-- The subalgebras of vectors with finite Gauss norm decrease with the exponent. -/
theorem gaussSubalgebra_anti {σ : ℝ} (hrσ : r ≤ σ) :
    gaussSubalgebra (π := π) (f := f) hf hO hπ hc hc1 (hr.trans_le hrσ) ≤
      gaussSubalgebra hf hO hπ hc hc1 hr := fun x hx ↦ by
  rw [mem_gaussSubalgebra] at hx ⊢
  exact hx.of_exponent_le (apply_nonneg f) hc.le hc1 hr.le hrσ

/-- The subalgebras of vectors with finite Gauss norm, for all exponents `ρ > 0`, are directed. -/
theorem directed_gaussSubalgebra : Directed (· ≤ ·) fun ρ : Ioi (0 : ℝ) ↦
    gaussSubalgebra (π := π) (f := f) hf hO hπ hc hc1 ρ.property :=
  Antitone.directed_le fun ρ _ h ↦ gaussSubalgebra_anti hf hO hπ hc hc1 ρ.property h

/-- If a Gauss norm is finite for the exponent `σ`, it is finite on every interval `[r, s]` with
endpoints in `(0, σ]`. -/
theorem gaussSubalgebra_le_gaussSubalgebraIcc {σ : ℝ} (hσ : 0 < σ) (hrσ : r ≤ σ) (hsσ : s ≤ σ) :
    gaussSubalgebra (π := π) (f := f) hf hO hπ hc hc1 hσ ≤
      gaussSubalgebraIcc hf hO hπ hc hc1 hr hs :=
  le_inf (gaussSubalgebra_anti hf hO hπ hc hc1 hr hrσ) (gaussSubalgebra_anti hf hO hπ hc hc1 hs hsσ)

/-- **The seminorm for a compact interval** `[r, s]`: the maximum of the Gauss norms for the two
endpoints. -/
noncomputable def gaussSeminormIcc :
    RingSeminorm (gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs) :=
  (gaussSeminorm hf hO hπ hc hc1 hr).comp (Subalgebra.inclusion
      (gaussSubalgebraIcc_le_left hf hO hπ hc hc1 hr hs)) ⊔
    (gaussSeminorm hf hO hπ hc hc1 hs).comp (Subalgebra.inclusion
      (gaussSubalgebraIcc_le_right hf hO hπ hc hc1 hr hs))

@[simp]
theorem gaussSeminormIcc_apply (x : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs) :
    gaussSeminormIcc hf hO hπ hc hc1 hr hs x =
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)) := by
  simp [gaussSeminormIcc]

theorem isNonarchimedean_gaussSeminormIcc :
    IsNonarchimedean (gaussSeminormIcc (π := π) hf hO hπ hc hc1 hr hs) := fun x y ↦ by
  have hx := (mem_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs).1 x.property
  have hy := (mem_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs).1 y.property
  simp only [gaussSeminormIcc_apply, Subalgebra.coe_add]
  rw [max_max_max_comm]
  exact max_le_max (gaussNorm_add_le_max hf hO hc hc1 hr hx.1 hy.1)
    (gaussNorm_add_le_max hf hO hc hc1 hs hx.2 hy.2)

/-- For `r ≤ s`, the seminorm for `[r, s]` is the largest of the Gauss norms `|·|_ρ` with
`ρ ∈ [r, s]`. -/
theorem isGreatest_gaussSeminormIcc (hrs : r ≤ s)
    (x : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs) :
    IsGreatest ((fun ρ ↦ gaussNorm f c ρ (x : W A)) '' Icc r s)
      (gaussSeminormIcc hf hO hπ hc hc1 hr hs x) := by
  have hx := (mem_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs).1 x.property
  rw [gaussSeminormIcc_apply]
  refine ⟨?_, forall_mem_image.2 fun ρ hρ ↦
    gaussNorm_le_max_of_mem_Icc (apply_nonneg f) hc.le hr.le hρ hx.1 hx.2⟩
  rcases max_choice (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)) with h | h <;> rw [h]
  exacts [mem_image_of_mem _ (left_mem_Icc.2 hrs), mem_image_of_mem _ (right_mem_Icc.2 hrs)]

/-- If `f` is a norm, so is the seminorm for an interval. -/
theorem gaussSeminormIcc_eq_zero_iff (hdef : ∀ a, f a = 0 → a = 0)
    (x : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs) :
    gaussSeminormIcc hf hO hπ hc hc1 hr hs x = 0 ↔ x = 0 := by
  have hx := (mem_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs).1 x.property
  refine ⟨fun h ↦ Subtype.ext ((gaussNorm_eq_zero_iff hdef hc hr hx.1).1 ?_),
    fun h ↦ by rw [h, map_zero]⟩
  rw [gaussSeminormIcc_apply] at h
  exact ((le_max_left _ _).trans h.le).antisymm (gaussNorm_nonneg (apply_nonneg f) _)

/-! ### Restriction to a smaller interval -/

section Restriction

/-- A ramified Witt vector with finite Gauss norms on `[r, s]` has finite Gauss norms on every
subinterval `[r', s']`. -/
theorem gaussSubalgebraIcc_le (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s) :
    gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs ≤
      gaussSubalgebraIcc hf hO hπ hc hc1 (hr.trans_le hrr')
        ((hr.trans_le hrr').trans_le hr's') := fun x hx ↦ by
  rw [mem_gaussSubalgebraIcc] at hx ⊢
  have h {ρ : ℝ} (hρ : ρ ∈ Icc r s) : HasGaussNorm f c ρ x :=
    .of_mem_Icc (apply_nonneg f) hc.le hr.le hρ hx.1 hx.2
  exact ⟨h ⟨hrr', hr's'.trans hs's⟩, h ⟨hrr'.trans hr's', hs's⟩⟩

/-- **Restriction to a smaller interval is contractive.** -/
theorem gaussSeminormIcc_inclusion_le (hrr' : r ≤ r') (hr's' : r' ≤ s') (hs's : s' ≤ s)
    (x : gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs) :
    gaussSeminormIcc hf hO hπ hc hc1 (hr.trans_le hrr') ((hr.trans_le hrr').trans_le hr's')
      (Subalgebra.inclusion (gaussSubalgebraIcc_le hf hO hπ hc hc1 hr hs hrr' hr's' hs's) x) ≤
      gaussSeminormIcc hf hO hπ hc hc1 hr hs x := by
  have hx := (mem_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs).1 x.property
  have h {ρ : ℝ} (hρ : ρ ∈ Icc r s) :=
    gaussNorm_le_max_of_mem_Icc (apply_nonneg f) hc.le hr.le hρ hx.1 hx.2
  rw [gaussSeminormIcc_apply, gaussSeminormIcc_apply, Subalgebra.coe_inclusion]
  exact max_le (h ⟨hrr', hr's'.trans hs's⟩) (h ⟨hrr'.trans hr's', hs's⟩)

end Restriction

/-! ### Frobenius -/

section Frobenius

/-- For power-multiplicative `f`, the Frobenius pulls the subalgebra for `[r, s]` back to the one
for `[q r, q s]`. -/
theorem frobenius_mem_gaussSubalgebraIcc_iff (hpow : IsPowMul f) :
    frobenius x ∈ gaussSubalgebraIcc (f := f) hf hO hπ hc hc1 hr hs ↔
      x ∈ gaussSubalgebraIcc (f := f) (r := q * r) (s := q * s) hf hO hπ hc hc1
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr)
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs) := by
  simp [hasGaussNorm_frobenius_iff hpow hπ]

/-- **The Frobenius carries exponents in `[r, s]` to exponents in `[q r, q s]`**: as a map of
functions it goes from the subalgebra for `[q r, q s]` to the one for `[r, s]`. -/
noncomputable def gaussFrobeniusIcc :
    gaussSubalgebraIcc (π := π) (f := f) (r := q * r) (s := q * s) hf hO hπ hc hc1
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr)
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs) →ₐ[O]
      gaussSubalgebraIcc (π := π) (f := f) hf hO hπ hc hc1 hr hs :=
  (frobenius.comp (Subalgebra.val _)).codRestrict _ fun x ↦ by
    have hx := (mem_gaussSubalgebraIcc ..).1 x.property
    exact (mem_gaussSubalgebraIcc ..).2
      ⟨hx.1.frobenius hπ hc.le hr.le, hx.2.frobenius hπ hc.le hs.le⟩

@[simp]
theorem coe_gaussFrobeniusIcc
    (x : gaussSubalgebraIcc (π := π) (f := f) (r := q * r) (s := q * s) hf hO hπ hc hc1
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr)
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)) :
    (gaussFrobeniusIcc hf hO hπ hc hc1 hr hs x : W A) = frobenius (x : W A) :=
  (rfl)

/-- The Frobenius is contractive from the seminorm for `[q r, q s]` to the one for `[r, s]`. -/
theorem gaussSeminormIcc_gaussFrobeniusIcc_le
    (x : gaussSubalgebraIcc (π := π) (f := f) (r := q * r) (s := q * s) hf hO hπ hc hc1
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr)
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)) :
    gaussSeminormIcc hf hO hπ hc hc1 hr hs (gaussFrobeniusIcc hf hO hπ hc hc1 hr hs x) ≤
      gaussSeminormIcc hf hO hπ hc hc1 _ _ x := by
  have hx := (mem_gaussSubalgebraIcc ..).1 x.property
  rw [gaussSeminormIcc_apply, gaussSeminormIcc_apply, coe_gaussFrobeniusIcc]
  exact max_le_max (gaussNorm_frobenius_le hπ hc.le hr.le hx.1)
    (gaussNorm_frobenius_le hπ hc.le hs.le hx.2)

/-- For power-multiplicative `f`, the Frobenius is isometric from the seminorm for `[q r, q s]` to
the one for `[r, s]`. -/
theorem gaussSeminormIcc_gaussFrobeniusIcc (hpow : IsPowMul f)
    (x : gaussSubalgebraIcc (π := π) (f := f) (r := q * r) (s := q * s) hf hO hπ hc hc1
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr)
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)) :
    gaussSeminormIcc hf hO hπ hc hc1 hr hs (gaussFrobeniusIcc hf hO hπ hc hc1 hr hs x) =
      gaussSeminormIcc hf hO hπ hc hc1 _ _ x := by
  simp [gaussNorm_frobenius hpow hπ]

end Frobenius

end TauCeti.RamifiedWittVector
