/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.Calculus.HadamardDeriv
public import TauCeti.Analysis.Normed.Lp.Infty
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Hadamard differentiability of the quantile functional

The quantile functional `quantileFunctional p z = inf {x | p ≤ z(x)}` on the space `ℓ^∞(ℝ)` of
bounded real functions (`TauCeti.BoundedFn ℝ`) takes a distribution function to its
`p`-quantile. If a nondecreasing bounded function `θ` has `θ(ξ) = p` and a derivative `f > 0` at
`ξ`, then the quantile functional is Hadamard differentiable at `θ`, within the nondecreasing
functions and tangentially to the functions continuous at `ξ`, with derivative `h ↦ -h(ξ)/f`
(`TauCeti.hasHadamardDerivWithinAt_quantileFunctional_of_monotone`). In particular this holds at
`ProbabilityTheory.cdf P` (the distribution function of `P` when `P` is a probability measure)
(`TauCeti.hasHadamardDerivWithinAt_quantileFunctional`).

The tangent set matters: for `θ` the uniform distribution function on `[0, 1]`, `p = 1/2` and
the direction `h = 1_{[1/2, ∞)}`, discontinuous at `ξ = 1/2`, every difference quotient is `0`.

## Main definitions

* `TauCeti.quantileFunctional p z`: the quantile functional `inf {x | p ≤ z(x)}` on `ℓ^∞(ℝ)`.

## Main results

* `TauCeti.quantileFunctional_eq`: the value `ξ` at a nondecreasing `z` with `z(ξ) ≥ p` and
  `z(x) < p` for `x < ξ`.
* `TauCeti.le_quantileFunctional`, `TauCeti.quantileFunctional_le`,
  `TauCeti.lt_of_lt_quantileFunctional`, `TauCeti.le_of_quantileFunctional_lt`: bounds and the
  bracketing of the quantile of a nondecreasing function.
* `TauCeti.hasHadamardDerivWithinAt_quantileFunctional_of_monotone`,
  `TauCeti.hasHadamardDerivWithinAt_quantileFunctional`: Hadamard differentiability.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 21.3,
  p. 306.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

/-- The quantile functional `inf {x | p ≤ z(x)}` on bounded real functions. For a distribution
function `z` and `0 < p < 1` it is the `p`-quantile; the value is the junk `0` when the set is
empty or unbounded below. -/
noncomputable def quantileFunctional (p : ℝ) (z : BoundedFn ℝ) : ℝ := sInf {x | p ≤ z x}

/-- The quantile functional is the infimum of the set where `z` is at least `p`. -/
theorem quantileFunctional_def (p : ℝ) (z : BoundedFn ℝ) :
    quantileFunctional p z = sInf {x | p ≤ z x} :=
  (rfl)

variable {p : ℝ} {z : BoundedFn ℝ}

/-- If `z(x) < p` below `a`, then `a` is a lower bound of `{x | p ≤ z(x)}`. -/
private theorem mem_lowerBounds_setOf_le {a : ℝ} (hlt : ∀ x < a, z x < p) :
    a ∈ lowerBounds {x | p ≤ z x} :=
  fun _ hx ↦ le_of_not_gt fun hxa ↦ (hlt _ hxa).not_ge hx

/-- For nondecreasing `z` with `z(a) < p`, `a` is a lower bound of `{x | p ≤ z(x)}`. -/
private theorem mem_lowerBounds_setOf_le_of_monotone (hz : Monotone z) {a : ℝ}
    (ha : z a < p) : a ∈ lowerBounds {x | p ≤ z x} :=
  mem_lowerBounds_setOf_le fun _ hxa ↦ (hz hxa.le).trans_lt ha

/-- For nondecreasing `z`, a point `a` with `z(a) < p` lies below the `p`-quantile, provided
`p ≤ z(b)` for some `b`. -/
theorem le_quantileFunctional (hz : Monotone z) {a b : ℝ} (ha : z a < p) (hb : p ≤ z b) :
    a ≤ quantileFunctional p z :=
  le_csInf ⟨b, hb⟩ (mem_lowerBounds_setOf_le_of_monotone hz ha)

/-- For nondecreasing `z`, a point `b` with `p ≤ z(b)` lies above the `p`-quantile, provided
`z(a) < p` for some `a`. -/
theorem quantileFunctional_le (hz : Monotone z) {a b : ℝ} (ha : z a < p) (hb : p ≤ z b) :
    quantileFunctional p z ≤ b :=
  csInf_le ⟨a, mem_lowerBounds_setOf_le_of_monotone hz ha⟩ hb

/-- For nondecreasing `z` with `z(a) < p` for some `a`, `z(x) < p` at every `x` below the
`p`-quantile. -/
theorem lt_of_lt_quantileFunctional (hz : Monotone z) {a x : ℝ} (ha : z a < p)
    (hx : x < quantileFunctional p z) : z x < p :=
  lt_of_not_ge (notMem_of_lt_csInf hx ⟨a, mem_lowerBounds_setOf_le_of_monotone hz ha⟩)

/-- For nondecreasing `z` with `p ≤ z(b)` for some `b`, `p ≤ z(x)` at every `x` above the
`p`-quantile. -/
theorem le_of_quantileFunctional_lt (hz : Monotone z) {b x : ℝ} (hb : p ≤ z b)
    (hx : quantileFunctional p z < x) : p ≤ z x :=
  let ⟨_, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ hx
  hy.trans (hz hyx.le)

/-- The `p`-quantile of `z` is `ξ` when `p ≤ z(ξ)` and `z(x) < p` for `x < ξ`. -/
theorem quantileFunctional_eq {ξ : ℝ} (hξ : p ≤ z ξ) (hlt : ∀ x < ξ, z x < p) :
    quantileFunctional p z = ξ :=
  le_antisymm (csInf_le ⟨ξ, mem_lowerBounds_setOf_le hlt⟩ hξ)
    (le_csInf ⟨ξ, hξ⟩ (mem_lowerBounds_setOf_le hlt))

/-- Near a point `ξ` where a nondecreasing `θ` has `θ(ξ) = p` and a derivative `f > 0`, the
`p`-quantiles of nondecreasing `zₙ → θ` tend to `ξ`, and eventually `zₙ` takes values below and
at least `p`. -/
private theorem tendsto_quantileFunctional {θ : BoundedFn ℝ} {ξ f : ℝ} (hξ : θ ξ = p)
    (hderiv : HasDerivAt θ f ξ) (hf : 0 < f) {z : ℕ → BoundedFn ℝ} (hz : ∀ n, Monotone (z n))
    (hlim : Tendsto z atTop (𝓝 θ)) :
    Tendsto (fun n ↦ quantileFunctional p (z n)) atTop (𝓝 ξ) ∧
      ∀ᶠ n in atTop, ∃ a b, z n a < p ∧ p ≤ z n b := by
  -- The slope `dslope θ ξ` is positive on `(ξ - δ₀, ξ + δ₀)`, so `θ(ξ - δ) < p < θ(ξ + δ)`.
  obtain ⟨δ₀, hδ₀, hS⟩ := Metric.eventually_nhds_iff.1 <|
    (continuousAt_dslope_same.2 hderiv.differentiableAt).eventually
      (lt_mem_nhds (by rwa [dslope_same, hderiv.deriv]))
  have hside (δ : ℝ) (h0 : 0 < δ) (h1 : δ < δ₀) : θ (ξ - δ) < p ∧ p < θ (ξ + δ) := by
    have e1 := sub_smul_dslope (⇑θ) ξ (ξ - δ)
    have e2 := sub_smul_dslope (⇑θ) ξ (ξ + δ)
    have s1 := hS (y := ξ - δ) (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0])
    have s2 := hS (y := ξ + δ) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0])
    simp only [smul_eq_mul, sub_sub_cancel_left, add_sub_cancel_left] at e1 e2
    constructor <;> nlinarith
  -- Eventually `zₙ(ξ - δ) < p ≤ zₙ(ξ + δ)`, since `zₙ → θ` uniformly.
  have key (δ : ℝ) (h0 : 0 < δ) (h1 : δ < δ₀) :
      ∀ᶠ n in atTop, z n (ξ - δ) < p ∧ p ≤ z n (ξ + δ) := by
    obtain ⟨hl, hr⟩ := hside δ h0 h1
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds θ (lt_min (sub_pos.2 hl)
      (sub_pos.2 hr)))] with n hn
    rw [dist_eq_norm] at hn
    have a1 := (abs_le.1 (lp.infty_abs_apply_sub_le_norm (z n) θ (ξ - δ))).2
    have a2 := (abs_le.1 (lp.infty_abs_apply_sub_le_norm (z n) θ (ξ + δ))).1
    have m := lt_min_iff.1 hn
    constructor <;> linarith
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    (key (δ₀ / 2) (by positivity) (by linarith)).mono fun n hn ↦ ⟨_, _, hn.1, hn.2⟩⟩
  · have h0 : 0 < min (ξ - a) δ₀ / 2 := by have := sub_pos.2 ha; positivity
    filter_upwards [key _ h0 (by linarith [min_le_right (ξ - a) δ₀])] with n hn
    linarith [le_quantileFunctional (hz n) hn.1 hn.2, min_le_left (ξ - a) δ₀]
  · have h0 : 0 < min (b - ξ) δ₀ / 2 := by have := sub_pos.2 hb; positivity
    filter_upwards [key _ h0 (by linarith [min_le_right (b - ξ) δ₀])] with n hn
    linarith [quantileFunctional_le (hz n) hn.1 hn.2, min_le_left (b - ξ) δ₀]

/-- The squeeze behind the derivative of the quantile functional: if `tₙ → 0`, `Sₙ, S'ₙ → f > 0`,
`Aₙ, Bₙ → c` and eventually `(uₙ - tₙ) Sₙ + Aₙ < 0 ≤ (uₙ + tₙ) S'ₙ + Bₙ`, then `uₙ → -f⁻¹ c`. -/
private theorem tendsto_of_bracket {u t S S' A B : ℕ → ℝ} {f c : ℝ} (hf : 0 < f)
    (ht : Tendsto t atTop (𝓝 0)) (hS : Tendsto S atTop (𝓝 f)) (hS' : Tendsto S' atTop (𝓝 f))
    (hA : Tendsto A atTop (𝓝 c)) (hB : Tendsto B atTop (𝓝 c))
    (hlow : ∀ᶠ n in atTop, (u n - t n) * S n + A n < 0)
    (hup : ∀ᶠ n in atTop, 0 ≤ (u n + t n) * S' n + B n) :
    Tendsto u atTop (𝓝 (-f⁻¹ * c)) := by
  have hl : Tendsto (fun n ↦ -t n - B n / S' n) atTop (𝓝 (-f⁻¹ * c)) := by
    convert (ht.neg.sub (hB.div hS' hf.ne')) using 2
    ring
  have hu : Tendsto (fun n ↦ t n - A n / S n) atTop (𝓝 (-f⁻¹ * c)) := by
    convert (ht.sub (hA.div hS hf.ne')) using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hup, hS'.eventually (lt_mem_nhds hf)] with n h1 h2
    have : -(u n + t n) ≤ B n / S' n := by rw [le_div_iff₀ h2]; nlinarith
    linarith
  · filter_upwards [hlow, hS.eventually (lt_mem_nhds hf)] with n h1 h2
    have : A n / S n < -(u n - t n) := by rw [div_lt_iff₀ h2]; nlinarith
    linarith

/-- The quantile bracket at `Q ± t²`, divided by the positive perturbation size `t`. -/
private theorem quantileFunctional_bracket {θ h : BoundedFn ℝ} {ξ t : ℝ} (hξ : θ ξ = p)
    (ht : 0 < t) (hz : Monotone (θ + t • h)) {a b : ℝ}
    (ha : (θ + t • h) a < p) (hb : p ≤ (θ + t • h) b) :
    (t⁻¹ * (quantileFunctional p (θ + t • h) - ξ) - t) *
        dslope θ ξ (quantileFunctional p (θ + t • h) - t ^ 2) +
        h (quantileFunctional p (θ + t • h) - t ^ 2) < 0 ∧
      0 ≤ (t⁻¹ * (quantileFunctional p (θ + t • h) - ξ) + t) *
        dslope θ ξ (quantileFunctional p (θ + t • h) + t ^ 2) +
        h (quantileFunctional p (θ + t • h) + t ^ 2) := by
  let Q := quantileFunctional p (θ + t • h)
  have hexp (s : ℝ) : (θ + t • h) (Q + s * t ^ 2) =
      p + t * ((t⁻¹ * (Q - ξ) + s * t) * dslope θ ξ (Q + s * t ^ 2) +
        h (Q + s * t ^ 2)) := by
    have heq := sub_smul_dslope (⇑θ) ξ (Q + s * t ^ 2)
    rw [smul_eq_mul, hξ] at heq
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht.ne']
    nlinarith [heq]
  constructor
  · have hlow := lt_of_lt_quantileFunctional hz ha (x := Q - t ^ 2) (by nlinarith)
    have heq := hexp (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at heq
    rw [heq] at hlow
    exact neg_of_mul_neg_right (by linarith) ht.le
  · have hup := le_of_quantileFunctional_lt hz hb (x := Q + t ^ 2) (by nlinarith)
    have heq := hexp 1
    simp only [one_mul] at heq
    rw [heq] at hup
    exact nonneg_of_mul_nonneg_right (by linarith) ht

/-- **The quantile functional is Hadamard differentiable** at a nondecreasing bounded function `θ`
with `θ(ξ) = p` and a derivative `f > 0` at `ξ`, within the nondecreasing functions and
tangentially to the functions continuous at `ξ`, with derivative `h ↦ -h(ξ)/f`. -/
theorem hasHadamardDerivWithinAt_quantileFunctional_of_monotone {θ : BoundedFn ℝ}
    (hθ : Monotone θ) {ξ f : ℝ} (hξ : θ ξ = p) (hderiv : HasDerivAt θ f ξ) (hf : 0 < f) :
    HasHadamardDerivWithinAt (quantileFunctional p) {z : BoundedFn ℝ | Monotone z}
      {h : BoundedFn ℝ | ContinuousAt h ξ} ((-f⁻¹) • lp.evalCLM ℝ (fun _ : ℝ ↦ ℝ) ∞ ξ) θ := by
  have hQθ : quantileFunctional p θ = ξ := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_quantileFunctional hξ hderiv hf (fun _ ↦ hθ) tendsto_const_nhds).1
  refine hasHadamardDerivWithinAt_iff.2 ⟨hθ, fun t h v ht ht0 hv hv₀ hdom ↦ ?_⟩
  have hzθ : Tendsto (fun n ↦ θ + t n • h n) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.add (ht0.smul hv)
  obtain ⟨hQ, hab⟩ := tendsto_quantileFunctional hξ hderiv hf hdom hzθ
  set Q := fun n ↦ quantileFunctional p (θ + t n • h n)
  have ht2 : Tendsto (fun n ↦ t n ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
  have ha : Tendsto (fun n ↦ Q n - t n ^ 2) atTop (𝓝 ξ) := by simpa using hQ.sub ht2
  have hb : Tendsto (fun n ↦ Q n + t n ^ 2) atTop (𝓝 ξ) := by simpa using hQ.add ht2
  -- The slopes of `θ` at `ξ` converge.
  have hS := continuousAt_dslope_same.2 hderiv.differentiableAt
  rw [ContinuousAt, dslope_same, hderiv.deriv] at hS
  have hbracket := hab.mono fun n hn ↦ by
    obtain ⟨a, b, ha', hb'⟩ := hn
    exact quantileFunctional_bracket hξ (ht n) (hdom n) ha' hb'
  simp only [smul_apply, lp.evalCLM_apply, smul_eq_mul]
  refine (tendsto_of_bracket (u := fun n ↦ (t n)⁻¹ * (Q n - ξ)) hf ht0 (hS.comp ha) (hS.comp hb)
    (lp.infty_tendsto_apply hv hv₀ ha) (lp.infty_tendsto_apply hv hv₀ hb)
    (hbracket.mono fun _ hn ↦ hn.1) (hbracket.mono fun _ hn ↦ hn.2)).congr fun n ↦ ?_
  simp [hQθ, Q]

/-- **The quantile functional is Hadamard differentiable at `ProbabilityTheory.cdf P`**: if
`ProbabilityTheory.cdf P` has value `p` and a derivative `f > 0` at `ξ`, then the quantile
functional is Hadamard differentiable at its representative `θ` in `ℓ^∞(ℝ)`, within the
nondecreasing functions and tangentially to the functions continuous at `ξ`, with derivative
`h ↦ -h(ξ)/f`. When `P` is a probability measure, `ProbabilityTheory.cdf P` is its distribution
function. -/
theorem hasHadamardDerivWithinAt_quantileFunctional (P : MeasureTheory.Measure ℝ)
    {θ : BoundedFn ℝ} (hθ : ⇑θ = ProbabilityTheory.cdf P) {ξ f : ℝ}
    (hξ : ProbabilityTheory.cdf P ξ = p) (hderiv : HasDerivAt (ProbabilityTheory.cdf P) f ξ)
    (hf : 0 < f) :
    HasHadamardDerivWithinAt (quantileFunctional p) {z : BoundedFn ℝ | Monotone z}
      {h : BoundedFn ℝ | ContinuousAt h ξ} ((-f⁻¹) • lp.evalCLM ℝ (fun _ : ℝ ↦ ℝ) ∞ ξ) θ := by
  rw [← hθ] at hξ hderiv
  exact hasHadamardDerivWithinAt_quantileFunctional_of_monotone
    (hθ ▸ ProbabilityTheory.monotone_cdf P) hξ hderiv hf

end TauCeti
