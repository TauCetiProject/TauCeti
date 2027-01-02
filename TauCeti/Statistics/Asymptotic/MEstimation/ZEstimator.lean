/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
import TauCeti.Probability.Moments.Sample.Convergence

/-!
# Asymptotic linearity of Z-estimators

Let `x₁, …, xₙ` be independent observations with law `P`, and let `θ'ₙ` be an approximate zero of
the estimating equation `∑ᵢ ψ_θ(xᵢ) = 0`. Suppose that `θ'ₙ → θ₀` in probability, that `ψ_{θ₀}` is
square integrable, and that `θ ↦ ψ_θ(x)` has a first-order expansion at `θ₀` with derivative `A(x)`
and remainder at most `D(x) ‖θ - θ₀‖²`, where `D` is integrable and `V = ∫ A dP` is invertible.
These hypotheses imply that `∫ ψ_{θ₀} dP = 0`. Then `θ'ₙ` is asymptotically linear:

`√n (θ'ₙ - θ₀) + V⁻¹ (n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ)) → 0` in probability.

The classical smoothness conditions, a second derivative in `θ` bounded near `θ₀` by an integrable
function, give such an expansion.

The parameter space is a normed space and `ψ` takes its values in an inner product space. No
measurability of the estimators is assumed.

## Main results

* `TauCeti.integral_eq_zero_of_zEstimator_expansion`: centering of the estimating function.
* `TauCeti.zEstimator_asymptotically_linear_of_expansion`: asymptotic linearity of Z-estimators
  from a first-order expansion with quadratic remainder.
* `TauCeti.zEstimator_asymptotically_linear_of_contDiffOn`: asymptotic linearity of Z-estimators
  under the classical smoothness conditions.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.3 and §5.6:
  Theorem 5.21, p. 52, and Theorem 5.41, p. 68.
-/

public section

open Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal

namespace TauCeti

section ZEstimator

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Linearized

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linearized estimating equation for one sample. If `ψ θ - ψ θ₀ - A (θ - θ₀)` is at most
`D ‖θ - θ₀‖²` at each observation, then, with `u = √n (θ - θ₀)`, the vector
`V u + n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ)` is at most `1 + ‖u‖` times the sum of the norms of
`n^{-1/2} ∑ᵢ ψ_θ(xᵢ)`, of `n⁻¹ ∑ᵢ A(xᵢ) - V`, and of `(n⁻¹ ∑ᵢ D(xᵢ)) (θ - θ₀)`. -/
private theorem _root_.ContinuousLinearMap.norm_inv_one_add_norm_smul_add_le
    {ψ : E → X → F} {A : X → E →L[ℝ] F} {D : X → ℝ} (V : E →L[ℝ] F) {θ θ₀ : E} {n : ℕ}
    {x : Fin n → X}
    (h : ∀ i, ‖ψ θ (x i) - ψ θ₀ (x i) - A (x i) (θ - θ₀)‖ ≤ D (x i) * ‖θ - θ₀‖ ^ 2) :
    ‖(1 + ‖√n • (θ - θ₀)‖)⁻¹ • (V (√n • (θ - θ₀)) + (√n)⁻¹ • ∑ i, ψ θ₀ (x i))‖ ≤
      ‖(√n)⁻¹ • ∑ i, ψ θ (x i)‖ + ‖(n : ℝ)⁻¹ • ∑ i, A (x i) - V‖ +
        ‖(n : ℝ)⁻¹ • ∑ i, D (x i)‖ * ‖θ - θ₀‖ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsn : (n : ℝ)⁻¹ = (√n)⁻¹ * (√n)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt n.cast_nonneg]
  set u := √n • (θ - θ₀) with hu
  have hθ : θ - θ₀ = (√n)⁻¹ • u := by rw [hu, inv_smul_smul₀ hs.ne']
  set R := (√n)⁻¹ • ∑ i, (ψ θ (x i) - ψ θ₀ (x i) - A (x i) (θ - θ₀)) with hR
  have hRle : ‖R‖ ≤ ‖(n : ℝ)⁻¹ • ∑ i, D (x i)‖ * ‖θ - θ₀‖ * ‖u‖ := by
    calc ‖R‖ ≤ (√n)⁻¹ * ∑ i, D (x i) * ‖θ - θ₀‖ ^ 2 := by
          rw [hR, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
          gcongr
          exact norm_sum_le_of_le _ fun i _ ↦ h i
      _ = (n : ℝ)⁻¹ • (∑ i, D (x i)) * ‖θ - θ₀‖ * ‖u‖ := by
          rw [← Finset.sum_mul, hu, norm_smul, Real.norm_of_nonneg hs.le, hsn, smul_eq_mul]
          field
      _ ≤ _ := by
          gcongr
          exact Real.le_norm_self _
  have hkey : V u + (√n)⁻¹ • ∑ i, ψ θ₀ (x i) =
      (√n)⁻¹ • ∑ i, ψ θ (x i) - R - ((n : ℝ)⁻¹ • ∑ i, A (x i) - V) u := by
    simp only [hR, hθ, Finset.sum_sub_distrib, sub_apply, smul_apply, sum_apply, map_smul,
      ← Finset.smul_sum, hsn]
    module
  have hpos : 0 < 1 + ‖u‖ := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, hkey]
  have h₁ := ((n : ℝ)⁻¹ • ∑ i, A (x i) - V).le_opNorm u
  have h₂ := (norm_sub_le ((√n)⁻¹ • ∑ i, ψ θ (x i) - R)
    (((n : ℝ)⁻¹ • ∑ i, A (x i) - V) u)).trans (add_le_add_left (norm_sub_le _ _) _)
  have h₃ : 0 ≤ ‖(n : ℝ)⁻¹ • ∑ i, D (x i)‖ * ‖θ - θ₀‖ := by positivity
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg ((√n)⁻¹ • ∑ i, ψ θ (x i))),
    norm_nonneg ((n : ℝ)⁻¹ • ∑ i, A (x i) - V)]

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {ψ : E → X → F} {θ₀ : E} {r : ℝ} {D : X → ℝ} {θhat : ∀ n, (Fin n → X) → E}

/-- The linearized estimating equation: under the hypotheses of
`zEstimator_asymptotically_linear_of_expansion`, `V u + n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ) = o_P(1 + ‖u‖)`,
where `u = √n (θ'ₙ - θ₀)`. -/
private theorem tendstoInProbability_inv_one_add_norm_smul_of_expansion [CompleteSpace F]
    (hr : 0 < r) {A : X → E →L[ℝ] F} (hexp : ∀ᵐ x ∂P, ∀ θ ∈ ball θ₀ r,
      ‖ψ θ x - ψ θ₀ x - A x (θ - θ₀)‖ ≤ D x * ‖θ - θ₀‖ ^ 2)
    (hD : Integrable D P) (hA : Integrable A P)
    (hcons : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) θhat atTop θ₀)
    (happrox : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, ψ (θhat n x) (x i)) atTop 0) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (1 + ‖√n • (θhat n x - θ₀)‖)⁻¹ •
        ((∫ x, A x ∂P) (√n • (θhat n x - θ₀)) + (√n)⁻¹ • ∑ i, ψ θ₀ (x i))) atTop 0 := by
  have hbound := ((happrox.prodMk hA.tendstoInProbability_inv_smul_sum_pi).prodMk
    (hD.tendstoInProbability_inv_smul_sum_pi.prodMk hcons)).continuousAt_comp
      (g := fun p : (F × (E →L[ℝ] F)) × (ℝ × E) ↦
        ‖p.1.1‖ + ‖p.1.2 - ∫ x, A x ∂P‖ + ‖p.2.1‖ * ‖p.2.2 - θ₀‖) (by fun_prop)
  simp only [norm_zero, sub_self, mul_zero, add_zero] at hbound
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have hlim := (tendstoInProbability_iff_dist.1 hbound ε hε).add
    (tendstoInProbability_iff_dist.1 hcons r hr)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i, ∀ θ ∈ ball θ₀ r,
      ‖ψ θ (x i) - ψ θ₀ (x i) - A (x i) (θ - θ₀)‖ ≤ D (x i) * ‖θ - θ₀‖ ^ 2 :=
    ae_all_iff.2 fun i ↦ Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ P) |>.eventually hexp
  refine le_trans (measure_mono_ae (hall.mono fun x hx hε' ↦ ?_)) (measure_union_le _ _)
  by_cases hθ : θhat n x ∈ ball θ₀ r
  · refine .inl ?_
    rw [Set.mem_ofPred, dist_zero_right] at hε' ⊢
    have hle := ContinuousLinearMap.norm_inv_one_add_norm_smul_add_le (∫ x, A x ∂P)
      (fun i ↦ hx i _ hθ)
    exact (hε'.trans hle).trans (Real.le_norm_self _)
  · exact .inr (not_lt.1 fun h ↦ hθ (mem_ball.2 h))

/-- If the linearized estimating equation holds at a consistent sequence of estimators, then the
Bochner integral at `θ₀` vanishes, including when it is zero by convention. -/
private theorem _root_.ContinuousLinearMap.integral_eq_zero_of_tendstoInProbability
    (V : E →L[ℝ] F)
    (hcons : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) θhat atTop θ₀)
    (h : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (1 + ‖√n • (θhat n x - θ₀)‖)⁻¹ •
        (V (√n • (θhat n x - θ₀)) + (√n)⁻¹ • ∑ i, ψ θ₀ (x i))) atTop 0) :
    ∫ x, ψ θ₀ x ∂P = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · exact integral_of_not_completeSpace hF
  by_cases hL1 : Integrable (ψ θ₀) P
  swap
  · exact integral_undef hL1
  have hbound := (h.prodMk hcons).continuousAt_comp
    (g := fun p : F × E ↦ (1 + ‖p.2 - θ₀‖) * ‖p.1‖ + ‖V (p.2 - θ₀)‖) (by fun_prop)
  simp only [norm_zero, sub_self, mul_zero, add_zero, map_zero] at hbound
  -- The sample means of `ψ_{θ₀}` tend to `0` in probability, besides tending to the mean.
  have hmean : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, ψ θ₀ (x i)) atTop 0 := by
    refine hbound.of_dist_le ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine .of_forall fun x ↦ ?_
    have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
    have hs0 : 0 < √(n : ℝ) := zero_lt_one.trans_le hs
    rw [dist_zero_right, dist_zero_right]
    refine le_trans ?_ (Real.le_norm_self _)
    set d := θhat n x - θ₀
    set w := (1 + ‖√n • d‖)⁻¹ • (V (√n • d) + (√n)⁻¹ • ∑ i, ψ θ₀ (x i)) with hw
    have hkey : (n : ℝ)⁻¹ • ∑ i, ψ θ₀ (x i) = ((√n)⁻¹ * (1 + ‖√n • d‖)) • w - V d := by
      have hscale (y : F) : (√n)⁻¹ • (√n)⁻¹ • y = (n : ℝ)⁻¹ • y := by
        rw [smul_smul, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg]
      rw [mul_smul, hw, smul_inv_smul₀ (by positivity)]
      simp [smul_add, hscale, hs0.ne']
    rw [hkey]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_add, inv_mul_cancel_left₀ hs0.ne', mul_one]
    gcongr
    exact inv_le_one_of_one_le₀ hs
  borelize F
  exact dirac_eq_dirac_iff.1 (tendstoInOuterDistribution_unique
    (tendstoInOuterDistribution_dirac_iff.2 hL1.tendstoInProbability_inv_smul_sum_pi)
    (tendstoInOuterDistribution_dirac_iff.2 hmean))

/-- For consistent approximate roots, a first-order expansion on a fixed ball with integrable
linear coefficient and quadratic bound forces the Bochner integral at `θ₀` to vanish.
For an integrable estimating function this gives the centering condition. -/
theorem integral_eq_zero_of_zEstimator_expansion
    (hr : 0 < r) {A : X → E →L[ℝ] F} (hexp : ∀ᵐ x ∂P, ∀ θ ∈ ball θ₀ r,
      ‖ψ θ x - ψ θ₀ x - A x (θ - θ₀)‖ ≤ D x * ‖θ - θ₀‖ ^ 2)
    (hD : Integrable D P) (hA : Integrable A P)
    (hcons : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) θhat atTop θ₀)
    (happrox : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, ψ (θhat n x) (x i)) atTop 0) :
    ∫ x, ψ θ₀ x ∂P = 0 := by
  by_cases hF : CompleteSpace F
  · exact (∫ x, A x ∂P).integral_eq_zero_of_tendstoInProbability hcons
      (tendstoInProbability_inv_one_add_norm_smul_of_expansion hr hexp hD hA hcons happrox)
  · exact integral_of_not_completeSpace hF

end Linearized

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {ψ : E → X → F} {θ₀ : E} {r : ℝ} {D : X → ℝ} {θhat : ∀ n, (Fin n → X) → E}

/-- **Asymptotic linearity of Z-estimators.** Let `ψ_{θ₀}` be square integrable, and suppose that
on a fixed ball around `θ₀` the first-order expansion
`‖ψ_θ(x) - ψ_{θ₀}(x) - A(x) (θ - θ₀)‖ ≤ D(x) ‖θ - θ₀‖²` holds for `P`-almost every `x`, with `D`
integrable and `V = ∫ A dP` invertible. If `θ'ₙ → θ₀` and `n^{-1/2} ∑ᵢ ψ_{θ'ₙ}(xᵢ) → 0` in
probability, then `√n (θ'ₙ - θ₀) + V⁻¹ (n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ)) → 0` in probability.

The hypotheses imply that `∫ ψ_{θ₀} dP = 0`, that `A` is integrable, and that `F` is complete. -/
theorem zEstimator_asymptotically_linear_of_expansion (hr : 0 < r) {A : X → E →L[ℝ] F}
    (hexp : ∀ᵐ x ∂P, ∀ θ ∈ ball θ₀ r,
      ‖ψ θ x - ψ θ₀ x - A x (θ - θ₀)‖ ≤ D x * ‖θ - θ₀‖ ^ 2)
    (hD : Integrable D P) (hL2 : MemLp (ψ θ₀) 2 P) {V : E ≃L[ℝ] F}
    (hV : ∫ x, A x ∂P = (V : E →L[ℝ] F))
    (hcons : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) θhat atTop θ₀)
    (happrox : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, ψ (θhat n x) (x i)) atTop 0) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ √n • (θhat n x - θ₀) + V.symm ((√n)⁻¹ • ∑ i, ψ θ₀ (x i))) atTop 0 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact tendstoInProbability_of_ae_dist_le tendsto_const_nhds
      (.of_forall fun _ ↦ .of_forall fun _ ↦ (dist_eq_zero.2 (Subsingleton.elim _ _)).le)
  -- The integral `V` is not `0`, so by the conventions for integrals `F` is complete and `A` is
  -- integrable.
  have hV0 : ∫ x, A x ∂P ≠ 0 := by
    rw [hV]
    exact norm_pos_iff.1 V.norm_pos
  have : CompleteSpace F := by_contra fun hF ↦ hV0 (integral_of_not_completeSpace
    (mt (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ E F).1 hF))
  have hA : Integrable A P := .of_integral_ne_zero hV0
  have h := tendstoInProbability_inv_one_add_norm_smul_of_expansion hr hexp hD hA hcons happrox
  rw [hV] at h
  exact V.tendstoInProbability_add_symm_of_inv_one_add_norm_smul
    (hL2.isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi
      ((V : E →L[ℝ] F).integral_eq_zero_of_tendstoInProbability hcons h)) h

/-- **Asymptotic linearity of Z-estimators under classical conditions** (compare van der Vaart,
Theorem 5.41). On a fixed ball around `θ₀`, assume that for `P`-almost every `x`, the map
`θ ↦ ψ_θ(x)` is twice continuously differentiable with second derivative bounded by an
integrable `D(x)`. Let `ψ_{θ₀}`
be square integrable, and let the integral `V` of the derivative of `ψ_θ` at `θ₀` be invertible. If
`θ'ₙ → θ₀` and `n^{-1/2} ∑ᵢ ψ_{θ'ₙ}(xᵢ) → 0` in probability, then
`√n (θ'ₙ - θ₀) + V⁻¹ (n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ)) → 0` in probability. -/
theorem zEstimator_asymptotically_linear_of_contDiffOn (hr : 0 < r)
    (hC2 : ∀ᵐ x ∂P, ContDiffOn ℝ 2 (fun θ ↦ ψ θ x) (ball θ₀ r))
    (hdom : ∀ᵐ x ∂P, ∀ θ ∈ ball θ₀ r, ‖iteratedFDeriv ℝ 2 (fun θ ↦ ψ θ x) θ‖ ≤ D x)
    (hD : Integrable D P) (hL2 : MemLp (ψ θ₀) 2 P) {V : E ≃L[ℝ] F}
    (hV : ∫ x, fderiv ℝ (fun θ ↦ ψ θ x) θ₀ ∂P = (V : E →L[ℝ] F))
    (hcons : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P) θhat atTop θ₀)
    (happrox : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, ψ (θhat n x) (x i)) atTop 0) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ √n • (θhat n x - θ₀) + V.symm ((√n)⁻¹ • ∑ i, ψ θ₀ (x i))) atTop 0 := by
  refine zEstimator_asymptotically_linear_of_expansion hr ?_ (hD.div_const 2) hL2 hV hcons happrox
  filter_upwards [hC2, hdom] with x hx hx' θ hθ
  exact hx.norm_sub_sub_fderiv_le_of_norm_iteratedFDeriv_two_le isOpen_ball (convex_ball _ _) hx'
    (mem_ball_self hr) hθ

end ZEstimator

end TauCeti
