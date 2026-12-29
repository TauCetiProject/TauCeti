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
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.StrongLaw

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

* `TauCeti.tendstoInProbability_add_symm_of_inv_one_add_norm_smul`: if `V u + G = o_P(1 + ‖u‖)` with
  `V` invertible and `G` bounded in probability, then `u + V⁻¹ G → 0` in probability.
* `TauCeti.isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi`: normalized sums
  `n^{-1/2} ∑ᵢ s(xᵢ)` of a centered square integrable statistic are bounded in probability.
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

section Linearization

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ∀ i, Ω i → E} {G : ∀ i, Ω i → F}

/-- If `V u + G = o_P(1 + ‖u‖)` with `V` invertible and `G` bounded in probability, then `u` is
bounded in probability. -/
private theorem isBoundedInProbabilityAlong_of_inv_one_add_norm_smul (V : E ≃L[ℝ] F)
    (hG : IsBoundedInProbabilityAlong μ G l)
    (h : TendstoInProbability μ (fun i ω ↦ (1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) l 0) :
    IsBoundedInProbabilityAlong μ u l := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨C, hC, hGC⟩ := isBoundedInProbabilityAlong_iff.1 hG (ε / 2) (half_pos hε)
  set K := ‖(V.symm : F →L[ℝ] E)‖ + 1
  have hK : 0 < K := by positivity
  have hev := (tendstoInProbability_iff_dist.1 h (2 * K)⁻¹ (by positivity)).eventually_le_const
    (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨1 + 2 * K * C, by positivity, ?_⟩
  filter_upwards [hGC, hev] with i h₁ h₂
  calc (μ i).real {ω | 1 + 2 * K * C < ‖u i ω‖}
      ≤ (μ i).real ({ω | C < ‖G i ω‖} ∪
          {ω | (2 * K)⁻¹ ≤ dist ((1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) 0}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, dist_zero_right,
          norm_smul, norm_inv] at hnot hω
        obtain ⟨hg, hs⟩ := hnot
        have hpos : 0 < 1 + ‖u i ω‖ := by positivity
        rw [Real.norm_of_nonneg hpos.le, inv_mul_lt_iff₀ hpos, ← div_eq_mul_inv,
          lt_div_iff₀ (by positivity)] at hs
        -- `u = V⁻¹ ((V u + G) - G)`, so `‖u‖ ≤ K ‖V u + G‖ + K C`.
        have hu : ‖u i ω‖ ≤ K * (‖V (u i ω) + G i ω‖ + ‖G i ω‖) := by
          calc ‖u i ω‖ = ‖(V.symm : F →L[ℝ] E) ((V (u i ω) + G i ω) - G i ω)‖ := by simp
            _ ≤ ‖(V.symm : F →L[ℝ] E)‖ * ‖(V (u i ω) + G i ω) - G i ω‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ _ := by
              gcongr
              · exact le_add_of_nonneg_right zero_le_one
              · exact norm_sub_le _ _
        nlinarith [mul_le_mul_of_nonneg_left hg hK.le]
    _ ≤ ε / 2 + ε / 2 := (measureReal_union_le _ _).trans
        (add_le_add h₁ (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h₂))
    _ = ε := add_halves ε

/-- **Solving a linearized equation.** Let `V` be an invertible continuous linear map and let `G` be
bounded in probability. If `(1 + ‖u‖)⁻¹ (V u + G) → 0` in probability, then `u + V⁻¹ G → 0` in
probability. Boundedness in probability of `u` is part of the conclusion, not a hypothesis. -/
theorem tendstoInProbability_add_symm_of_inv_one_add_norm_smul (V : E ≃L[ℝ] F)
    (hG : IsBoundedInProbabilityAlong μ G l)
    (h : TendstoInProbability μ (fun i ω ↦ (1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) l 0) :
    TendstoInProbability μ (fun i ω ↦ u i ω + V.symm (G i ω)) l 0 := by
  have hu := isBoundedInProbabilityAlong_of_inv_one_add_norm_smul V hG h
  have hu' : IsBoundedInProbabilityAlong μ (fun i ω ↦ 1 + ‖u i ω‖) l :=
    (isBoundedInProbabilityAlong_of_norm_le (C := 1) (.of_forall fun _ ↦ .of_forall fun _ ↦
      norm_one.le)).add (hu.mono (.of_forall fun _ ↦ .of_forall fun _ ↦ (norm_norm _).le))
  have hVu := (hu'.smul_tendstoInProbability_zero h).continuousAt_comp
    V.symm.continuous.continuousAt
  rw [map_zero] at hVu
  refine hVu.of_dist_le (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [smul_inv_smul₀ (by positivity), map_add, V.symm_apply_apply]

end Linearization

section Sample

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- **The weak law of large numbers for samples of size `n`.** -/
private theorem tendstoInProbability_inv_smul_sum_pi {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {s : X → G} (hs : Integrable s P) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  borelize G
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    Probability.tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ ↦ P) (ι := fun n ↦ Fin n) (f := fun _ ↦ Fin.val)
      (F := fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) (fun _ ↦ Fin.val_injective)
      (fun _ ↦ HasLaw.id) (fun n ↦ ?_) ?_ hε
  · exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hs.1.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving).const_smul
        _).aemeasurable
  · filter_upwards [Probability.strong_law_ae_infinitePi P hs] with ω hω
    simpa only [Fin.sum_univ_eq_sum_range fun i ↦ s (ω i)] using hω

/-- **Normalized sums are bounded in probability.** If the statistic `s` is square integrable for
the probability measure `P`, with values in a Hilbert space and `∫ s dP = 0`, then the sums
`n^{-1/2} ∑ᵢ s(xᵢ)` over `n` independent observations from `P` are bounded in probability. -/
theorem isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {s : X → F} (hs : MemLp s 2 P)
    (hs0 : ∫ x, s x ∂P = 0) :
    IsBoundedInProbabilityAlong (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, s (x i)) atTop := by
  borelize F
  refine isBoundedInProbabilityAlong_of_eLpNorm_le (p := 1)
    (C := ENNReal.ofReal √(∫ x, ‖s x‖ ^ 2 ∂P)) one_ne_zero ENNReal.one_ne_top
    ENNReal.ofReal_ne_top ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hmem (i : Fin n) : MemLp (fun x : Fin n → X ↦ s (x i)) 2 (Measure.pi fun _ ↦ P) :=
    hs.comp_measurePreserving (hmp i)
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → X) ↦ s (x i)) (Measure.pi fun _ ↦ P) :=
    iIndepFun_pi (X := fun _ ↦ s) fun _ ↦ hs.aestronglyMeasurable.aemeasurable
  have hsum := integral_norm_sum_le_of_pairwise_indepFun (s := Finset.univ)
    (v := ∫ x, ‖s x‖ ^ 2 ∂P) (fun i _ ↦ hmem i)
    (fun i _ ↦ by rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) hs.aestronglyMeasurable, hs0])
    (fun i _ j _ hij ↦ hind.indepFun hij)
    (fun i _ ↦ (integral_comp_eval (μ := fun _ : Fin n ↦ P) (f := fun y ↦ ‖s y‖ ^ 2)
      (hs.aestronglyMeasurable.norm.pow 2)).le)
  have hint : Integrable (fun x : Fin n → X ↦ (√n)⁻¹ • ∑ i, s (x i)) (Measure.pi fun _ ↦ P) :=
    (integrable_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two).smul _
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg hn'.le]
  rw [integral_const_mul, inv_mul_le_iff₀ hn', ← Real.sqrt_mul (Nat.cast_nonneg n)]
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

end Sample

section ZEstimator

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Linearized

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linearized estimating equation for one sample. If `ψ θ - ψ θ₀ - A (θ - θ₀)` is at most
`D ‖θ - θ₀‖²` at each observation, then, with `u = √n (θ - θ₀)`, the vector
`V u + n^{-1/2} ∑ᵢ ψ_{θ₀}(xᵢ)` is at most `1 + ‖u‖` times the sum of the norms of
`n^{-1/2} ∑ᵢ ψ_θ(xᵢ)`, of `n⁻¹ ∑ᵢ A(xᵢ) - V`, and of `(n⁻¹ ∑ᵢ D(xᵢ)) (θ - θ₀)`. -/
private theorem norm_inv_one_add_norm_smul_add_le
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
  have hbound := ((happrox.prodMk (tendstoInProbability_inv_smul_sum_pi hA)).prodMk
    ((tendstoInProbability_inv_smul_sum_pi hD).prodMk hcons)).continuousAt_comp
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
    exact (hε'.trans (norm_inv_one_add_norm_smul_add_le _ fun i ↦ hx i _ hθ)).trans
      (Real.le_norm_self _)
  · exact .inr (not_lt.1 fun h ↦ hθ (mem_ball.2 h))

/-- If the linearized estimating equation holds at a consistent sequence of estimators, then the
estimating function has mean `0` at `θ₀`. -/
private theorem integral_eq_zero_of_tendstoInProbability (V : E →L[ℝ] F)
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
      rw [mul_smul, hw, smul_inv_smul₀ (by positivity), smul_add, map_smul,
        inv_smul_smul₀ hs0.ne', add_sub_cancel_left, smul_smul, ← mul_inv,
        Real.mul_self_sqrt n.cast_nonneg]
    rw [hkey]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_add, inv_mul_cancel_left₀ hs0.ne', mul_one]
    gcongr
    exact inv_le_one_of_one_le₀ hs
  -- The limit in probability is unique.
  by_contra hne
  have hpos : 0 < dist (∫ x, ψ θ₀ x ∂P) 0 / 2 := half_pos (dist_pos.2 hne)
  have hlim := (tendstoInProbability_iff_dist.1 (tendstoInProbability_inv_smul_sum_pi hL1) _
    hpos).add (tendstoInProbability_iff_dist.1 hmean _ hpos)
  rw [add_zero] at hlim
  refine absurd (ge_of_tendsto' hlim fun n ↦ ?_) (not_le.2 zero_lt_one)
  rw [← measure_univ (μ := Measure.pi fun _ : Fin n ↦ P)]
  refine (measure_mono fun x _ ↦ ?_).trans (measure_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have := dist_triangle_left (∫ x, ψ θ₀ x ∂P) 0 ((n : ℝ)⁻¹ • ∑ i, ψ θ₀ (x i))
  linarith [hnot.1, hnot.2]

end Linearized

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {ψ : E → X → F} {θ₀ : E} {r : ℝ} {D : X → ℝ} {θhat : ∀ n, (Fin n → X) → E}

/-- **Asymptotic linearity of Z-estimators.** Let `ψ_{θ₀}` be square integrable, and suppose that
for `P`-almost every `x` the first-order expansion
`‖ψ_θ(x) - ψ_{θ₀}(x) - A(x) (θ - θ₀)‖ ≤ D(x) ‖θ - θ₀‖²` holds on a ball around `θ₀`, with `D`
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
  have hV0 : ∫ x, A x ∂P ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (V.injective (by rw [← V.coe_coe, ← hV, h0, zero_apply, zero_apply]))
  have : CompleteSpace F := by_contra fun hF ↦ hV0 (integral_of_not_completeSpace
    (mt (SeparatingDual.completeSpace_continuousLinearMap_iff ℝ E F).1 hF))
  have hA : Integrable A P := .of_integral_ne_zero hV0
  have h := tendstoInProbability_inv_one_add_norm_smul_of_expansion hr hexp hD hA hcons happrox
  rw [hV] at h
  exact tendstoInProbability_add_symm_of_inv_one_add_norm_smul V
    (isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi hL2
      (integral_eq_zero_of_tendstoInProbability _ hcons h)) h

/-- **Asymptotic linearity of Z-estimators under classical conditions** (compare van der Vaart,
Theorem 5.41). For `P`-almost every `x`, let `θ ↦ ψ_θ(x)` be twice continuously differentiable on a
ball around `θ₀`, with second derivative at most `D(x)` there for an integrable `D`. Let `ψ_{θ₀}`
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
