/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Ratios, reciprocals of vanishing powers and one-sided bounds

Mathlib's `Mathlib/Topology/Algebra/Order/Field.lean` proves
`tendsto_bdd_div_atTop_nhds_zero`: a numerator confined to a fixed interval, divided by a
denominator that diverges to `atTop`, tends to `0`. This file records the companion statement
for a numerator that is *not* bounded but instead tracks the denominator: if `f` agrees with `g`
up to a two-sided additive bounded error and `g` diverges, then `f / g` tends to `1`.

It also records that the reciprocal of a power of `x - a` diverges to `atTop` as `x` tends to `a`
from the right exactly when the exponent is positive, and likewise for `a - x` from the left.
These are the one-sided blow-ups of `tendsto_inv_nhdsGT_zero` along a vanishing power, and their
consequence that `x / (a - x)` diverges as `x` tends to `a` from the left exactly when `a > 0`.
Multiplication by a positive constant maps the right neighbourhoods of `0` into themselves, and
`r * c` tends to `0` as `r` tends to `0` from above. More generally, the product of eventually
positive convergent scales and scales tending to `0` from above tends to `0` from above, and if
`ε / κ` tends to `0` from above with `κ` eventually positive, then any fixed multiple of `ε` is
eventually at most any fixed positive multiple of `κ`. Finally,
it records the one-sided bound `x ^ n < 1`, for `n ≠ 0`, for `x` sufficiently close to `1` from
below. A strict bound `c < a` persists for `C ^ n * c` for some `C > 1` in a densely ordered
topological monoid.

Dilations sufficiently close to one from above sample a symmetric open interval through its
half-open version, avoiding both endpoint signs.

## Main results

* `TauCeti.tendsto_div_nhds_one_of_le_add_const_of_sub_const_le` — if `g` tends to `atTop`
  along `l` and,
  eventually along `l`, `g - C₂ ≤ f ≤ g + C₁` for constants `C₁` and `C₂`, then `f / g` tends
  to `1`. No property of the denominator beyond divergence is used: the additive error washes
  out because `g` blows up.
* `Filter.Tendsto.add_const_div_atTop` — if `f / g` tends to `b` and `g` to `atTop`, then
  `(f + c) / g` tends to `b` for every constant `c`.
* `TauCeti.tendsto_inv_pow_sub_nhdsGT_iff`, `TauCeti.tendsto_inv_pow_sub_nhdsLT_iff` —
  `((x - a) ^ k)⁻¹` tends to `atTop` as `x` tends to `a` from the right, and `((a - x) ^ k)⁻¹`
  tends to `atTop` as `x` tends to `a` from the left, if and only if `k ≠ 0`.
* `TauCeti.tendsto_div_sub_nhdsLT_iff` — `x / (a - x)` tends to `atTop` as `x` tends to `a` from
  the left if and only if `0 < a`.
* `TauCeti.eventually_pow_lt_one_nhdsLT_one` — for `n ≠ 0`, eventually `x ^ n < 1` along
  `𝓝[<] 1`, in any linearly ordered monoid with zero in which `0 ≤ 1` and left multiplication by
  a nonnegative element is monotone.
* `TauCeti.tendsto_const_mul_nhdsGT_zero` — `x ↦ c x` maps `𝓝[>] 0` into itself for `c > 0`, in an
  ordered field and in `ℝ≥0` alike.
* `TauCeti.tendsto_mul_const_nhdsGT_zero` — `r * c` tends to `0` as `r` tends to `0` from
  above.
* `TauCeti.tendsto_mul_nhdsGT_zero` — along eventually positive scales `ε → ε₀` and scales
  `ε' → 0⁺`, the products `ε ε'` tend to `0⁺`.
* `TauCeti.eventually_mul_le_mul_of_tendsto_div` — if `ε / κ → 0` and `κ` is eventually
  positive, then `K ε ≤ r κ` eventually, for any `K` and any `r > 0`.
* `TauCeti.exists_one_lt_pow_mul_lt` — a strict bound persists after multiplication by a fixed
  natural power of a factor greater than one.

* `TauCeti.eventually_mul_mem_Ico_iff_abs_lt` — dilating a sample point slightly away from
  zero samples the symmetric open interval through its half-open version, away from endpoints.

## Implementation notes

The two error bounds are taken as separate `∃ C, ∀ᶠ …` hypotheses rather than as a single
bound on `|f - g|`, because a caller that derives the two inequalities from different estimates
arrives holding them in that shape and would otherwise have to recombine them.

The two multiplication lemmas only need multiplication to be continuous in each argument
separately (`SeparatelyContinuousMul`).

## References

Adapted from `tendsto_ratio_one_of_div_atTop_pm_bounded` in
`CebotarevDensity/ForMathlib/LogOneDivSubOne.lean` of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit `8575c9df1ae0a61120ab5c964c7911414254bec7`. The source states it
over `ℝ`; the statement here is over an arbitrary linearly ordered topological field.
-/

public section

/-- Adding a constant to the numerator does not change the limit of a ratio whose denominator
diverges. -/
theorem Filter.Tendsto.add_const_div_atTop {𝕜 α : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter α} {f g : α → 𝕜}
    {b : 𝕜} (hf : Tendsto (fun s ↦ f s / g s) l (nhds b)) (hg : Tendsto g l atTop) (c : 𝕜) :
    Tendsto (fun s ↦ (f s + c) / g s) l (nhds b) := by
  simpa only [add_div, add_zero] using hf.add (hg.const_div_atTop c)

namespace TauCeti

open Filter Topology

/-- A ratio whose denominator diverges and whose numerator tracks it up to a two-sided additive
bounded error tends to `1`. Contrast `tendsto_bdd_div_atTop_nhds_zero`, whose numerator is confined
to a fixed interval and whose ratio tends to `0`. -/
theorem tendsto_div_nhds_one_of_le_add_const_of_sub_const_le {𝕜 α : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    {l : Filter α} {g f : α → 𝕜}
    (hg : Tendsto g l atTop) (h_le : ∃ C : 𝕜, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C : 𝕜, ∀ᶠ s in l, g s - C ≤ f s) : Tendsto (fun s ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower
  -- the additive error washes out under division because the denominator blows up
  have h0 : Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  exact (add_zero (1 : 𝕜) ▸ h0.const_add 1).congr' <|
    (hg.eventually_gt_atTop 0).mono fun s h ↦ by grind

/-- A strict bound `c < a` persists after multiplication by a fixed natural power of some
factor greater than one. -/
theorem exists_one_lt_pow_mul_lt {α : Type*} [Monoid α] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMaxOrder α] [ContinuousMul α]
    {c a : α} (hca : c < a) (n : ℕ) :
    ∃ C : α, 1 < C ∧ C ^ n * c < a := by
  have hcont : ContinuousAt (fun C : α ↦ C ^ n * c) 1 := by fun_prop
  have hnear : ∀ᶠ C in 𝓝 (1 : α), C ^ n * c < a :=
    hcont.eventually_lt_const (by simpa only [one_pow, one_mul] using hca)
  obtain ⟨C, hCa, hC⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (1 : α))
  exact ⟨C, hC, hCa⟩

/-- A nonzero power is strictly less than one sufficiently close to one from below. -/
theorem eventually_pow_lt_one_nhdsLT_one {𝕜 : Type*} [MonoidWithZero 𝕜] [LinearOrder 𝕜]
    [ZeroLEOneClass 𝕜] [PosMulMono 𝕜] [TopologicalSpace 𝕜] [ClosedIicTopology 𝕜] {n : ℕ}
    (hn : n ≠ 0) : ∀ᶠ x : 𝕜 in 𝓝[<] 1, x ^ n < 1 := by
  cases subsingleton_or_nontrivial 𝕜
  · -- In the trivial monoid nothing lies below `1`.
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact absurd (Subsingleton.elim x 1) hx.ne
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact pow_lt_one₀ hx.1.le hx.2 hn

/-- A linear function `r ↦ r * c` tends to `0` as `r` tends to `0` from above. -/
theorem tendsto_mul_const_nhdsGT_zero {𝕜 : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [TopologicalSpace 𝕜] [SeparatelyContinuousMul 𝕜] (c : 𝕜) :
    Tendsto (fun r : 𝕜 ↦ r * c) (𝓝[>] 0) (𝓝 0) :=
  ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds

section InvPow

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] {a : 𝕜}

/-- The reciprocal of `(x - a) ^ k` tends to `+∞` from the right of `a` if and only if `k ≠ 0`. -/
theorem tendsto_inv_pow_sub_nhdsGT_iff {k : ℕ} :
    Tendsto (fun x ↦ ((x - a) ^ k)⁻¹) (𝓝[>] a) atTop ↔ k ≠ 0 := by
  refine ⟨?_, fun hk ↦ tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · rintro h rfl
    simp only [pow_zero, inv_one] at h
    exact not_tendsto_const_atTop _ _ h
  · exact (Continuous.tendsto' (f := fun x : 𝕜 ↦ (x - a) ^ k) (by fun_prop) a 0
      (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k

/-- The reciprocal of `(a - x) ^ k` tends to `+∞` from the left of `a` if and only if `k ≠ 0`. -/
theorem tendsto_inv_pow_sub_nhdsLT_iff {k : ℕ} :
    Tendsto (fun x ↦ ((a - x) ^ k)⁻¹) (𝓝[<] a) atTop ↔ k ≠ 0 := by
  refine ⟨?_, fun hk ↦ tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · rintro h rfl
    simp only [pow_zero, inv_one] at h
    exact not_tendsto_const_atTop _ _ h
  · exact (Continuous.tendsto' (f := fun x : 𝕜 ↦ (a - x) ^ k) (by fun_prop) a 0
      (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k

/-- The ratio `x / (a - x)` tends to `+∞` from the left of `a` if and only if `0 < a`. -/
theorem tendsto_div_sub_nhdsLT_iff :
    Tendsto (fun x : 𝕜 ↦ x / (a - x)) (𝓝[<] a) atTop ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · -- Near `a` from the left the denominator is positive, so a positive ratio forces `0 < x < a`.
    obtain ⟨x, hx, hxa⟩ := ((h.eventually_gt_atTop 0).and self_mem_nhdsWithin).exists
    exact ((div_pos_iff_of_pos_right (sub_pos.2 hxa)).1 hx).trans hxa
  · have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pos_mul_atTop ha
      (tendsto_inv_pow_sub_nhdsLT_iff (a := a).2 one_ne_zero)
    simpa [div_eq_mul_inv] using h

end InvPow

/-- Multiplication by a constant `c > 0` maps the right neighbourhoods of `0` into themselves. This
is the `Tendsto` form of Mathlib's `eventually_nhdsGT_zero_mul_left`, stated for any ordered type
with a separately continuous strictly monotone multiplication, such as an ordered field or
`ℝ≥0`. -/
theorem tendsto_const_mul_nhdsGT_zero {𝕜 : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [PosMulStrictMono 𝕜] [TopologicalSpace 𝕜] [SeparatelyContinuousMul 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) :=
  by simpa only [mul_zero, id_eq] using
    Filter.TendstoNhdsWithinIoi.const_mul hc (tendsto_id (x := 𝓝[>] (0 : 𝕜)))

/-- **Composed scales.** Along eventually positive scales `ε → ε₀` and scales `ε' → 0⁺`, the
composed scales `ε ε'` tend to `0⁺`. -/
theorem tendsto_mul_nhdsGT_zero {𝕜 ι : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [PosMulStrictMono 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜] {l : Filter ι} {ε ε' : ι → 𝕜}
    {ε₀ : 𝕜}
    (hε : ∀ᶠ n in l, 0 < ε n) (hε₀ : Tendsto ε l (𝓝 ε₀)) (hε' : Tendsto ε' l (𝓝[>] 0)) :
    Tendsto (fun n ↦ ε n * ε' n) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨by simpa using hε₀.mul (tendsto_nhds_of_tendsto_nhdsWithin hε'), ?_⟩
  filter_upwards [hε, hε'.eventually self_mem_nhdsWithin] with n h₁ h₂
  exact mul_pos h₁ h₂

/-- **Comparing scales.** If `εₙ / κₙ` tends to `0` and `κₙ` is eventually positive,
then `K εₙ` is eventually at most `r κₙ`, for any `K` and any `r > 0`. With `κₙ = 1` this says
that `K εₙ` is eventually at most `r` when `εₙ → 0⁺`. -/
theorem eventually_mul_le_mul_of_tendsto_div {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {ε κ : ι → 𝕜}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝 0)) (hκ : ∀ᶠ n in l, 0 < κ n) (K : 𝕜) {r : 𝕜}
    (hr : 0 < r) : ∀ᶠ n in l, K * ε n ≤ r * κ n := by
  filter_upwards [(hεκ.const_mul K).eventually_le_const
    (by rwa [mul_zero]), hκ] with n hn hκn
  calc K * ε n = K * (ε n / κ n) * κ n := by field_simp
    _ ≤ r * κ n := mul_le_mul_of_nonneg_right hn hκn.le

/-- Dilations sufficiently close to one from above sample a symmetric open interval through
its half-open version, avoiding both endpoints. -/
theorem eventually_mul_mem_Ico_iff_abs_lt {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [SeparatelyContinuousMul 𝕜]
    (x a : 𝕜) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (1 : 𝕜),
      (-a ≤ t * x ∧ t * x < a ↔ |x| < a) ∧ t * x ≠ -a ∧ t * x ≠ a := by
  by_cases hx : |x| < a
  · have hcont : Continuous (fun t : 𝕜 ↦ |t * x|) := by fun_prop
    have hnear : ∀ᶠ t in 𝓝[>] (1 : 𝕜), |t * x| < a :=
      ((hcont.continuousAt (x := 1)).eventually
        (gt_mem_nhds (by simpa using hx))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear] with t ht
    have ht' := abs_lt.mp ht
    exact ⟨iff_of_true ⟨ht'.1.le, ht'.2⟩ hx, ht'.1.ne', ht'.2.ne⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hgt : a < |t * x| := by
      rw [abs_mul, abs_of_pos ht0]
      exact (le_of_not_gt hx).trans_lt (lt_mul_of_one_lt_left (ha.trans_le
        (le_of_not_gt hx)) ht)
    have hnot : ¬ (-a ≤ t * x ∧ t * x < a) := by
      intro h
      exact (not_le_of_gt hgt) (abs_le.mpr ⟨h.1, h.2.le⟩)
    refine ⟨iff_of_false hnot hx, ?_, ?_⟩
    · intro heq
      simp [heq, abs_of_pos ha] at hgt
    · intro heq
      simp [heq, abs_of_pos ha] at hgt

end TauCeti
