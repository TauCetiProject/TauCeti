/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Normed.Lp.Infty
public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
public import TauCeti.Statistics.Asymptotic.EmpiricalProcess.BrownianBridge
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Probability.CentralLimitTheorem.Multivariate

/-!
# The empirical process and Donsker classes

Let `P` be a probability measure on `X` and `f : T → X → ℝ` a class of functions indexed by `T`.
For a sample `x : Fin n → X` the empirical process is the path
`t ↦ √n (ℙₙ f_t - P f_t)`, where `ℙₙ f_t = n⁻¹ ∑ᵢ f_t (xᵢ)` and `P f_t = ∫ f_t dP`, viewed as an
element of the space `ℓ^∞(T)` of bounded functions on `T`. It is in general not a measurable map
into `ℓ^∞(T)`, so its convergence is weak convergence in the sense of Hoffmann-Jørgensen. The
class is Donsker when this convergence holds with a tight limit.

## Main definitions

* `TauCeti.empiricalProcess P f n x`: the empirical process of the sample `x` of size `n`.
* `TauCeti.IsDonsker P f`: the centred values `t ↦ f t x - P f_t` are bounded at every point, and
  the empirical process under the product measures `Pⁿ` converges weakly in `ℓ^∞(T)` to a tight
  Borel probability measure.

## Main results

* `TauCeti.marginal_empiricalProcess`: at finitely many points `t₁, …, tₘ` the empirical process
  is the normalized sum `n^{-1/2} ∑ᵢ (f_{tₐ} (xᵢ) - P f_{tₐ})ₐ`.
* `TauCeti.IsDonsker.isBrownianBridgeLaw`: the weak limit of the empirical process of a Donsker
  class of square-integrable functions is its Brownian bridge law.
* `TauCeti.IsDonsker.tendstoInProbability_iSup_abs`: a Donsker class is Glivenko–Cantelli in outer
  probability, `sup_t |ℙₙ f_t - P f_t| → 0`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.2,
  pp. 269–270.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti

variable {X T : Type*} [MeasurableSpace X] {P : Measure X} {f : T → X → ℝ}

/-- The empirical process `t ↦ √n (ℙₙ f_t - P f_t)` of a sample `x` of size `n`, with
`ℙₙ f_t = n⁻¹ ∑ᵢ f_t (xᵢ)` and `P f_t = ∫ f_t dP`, as an element of `ℓ^∞(T)`. When its path is
unbounded it is the junk value `0`; under the boundedness clause of `TauCeti.IsDonsker` it is
the path itself (`TauCeti.empiricalProcess_apply`). -/
noncomputable def empiricalProcess (P : Measure X) (f : T → X → ℝ) (n : ℕ) (x : Fin n → X) :
    BoundedFn T :=
  BoundedFn.lift fun t ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P)

/-- Unfolding lemma for `TauCeti.empiricalProcess`. -/
theorem empiricalProcess_def (P : Measure X) (f : T → X → ℝ) (n : ℕ) (x : Fin n → X) :
    empiricalProcess P f n x =
      BoundedFn.lift fun t ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P) :=
  (rfl)

/-- `√n (n⁻¹ ∑ᵢ yᵢ - c) = n^{-1/2} ∑ᵢ (yᵢ - c)`, including for `n = 0`, where both sides
vanish. -/
private theorem sqrt_mul_inv_mul_sum_sub (n : ℕ) (y : Fin n → ℝ) (c : ℝ) :
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, y i - c) = (√(n : ℝ))⁻¹ * ∑ i, (y i - c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn'.le]

/-- When the centred values of the class are bounded at every point, the path of the empirical
process is bounded. -/
private theorem memℓp_empiricalProcess
    (hbdd : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|)) (n : ℕ) (x : Fin n → X) :
    Memℓp (fun t ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P)) ∞ := by
  choose C hC using fun i ↦ hbdd (x i)
  refine memℓp_infty ⟨(√(n : ℝ))⁻¹ * ∑ i, C i, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, sqrt_mul_inv_mul_sum_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨t, rfl⟩)

/-- When the centred values of the class are bounded at every point, the empirical process at
`t` is `√n (ℙₙ f_t - P f_t)`. -/
theorem empiricalProcess_apply (hbdd : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|))
    (n : ℕ) (x : Fin n → X) (t : T) :
    empiricalProcess P f n x t = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P) := by
  rw [empiricalProcess_def, BoundedFn.coe_lift (memℓp_empiricalProcess hbdd n x)]

/-- When the centred values of the class are bounded at every point, the norm of the empirical
process is `√n sup_t |ℙₙ f_t - P f_t|`. -/
theorem norm_empiricalProcess (hbdd : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|))
    (n : ℕ) (x : Fin n → X) :
    ‖empiricalProcess P f n x‖ =
      √(n : ℝ) * ⨆ t, |(n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P| := by
  simp_rw [lp.norm_eq_ciSup, empiricalProcess_apply hbdd, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _) _).symm

/-- When the centred values of the class are bounded at every point, the marginal of the empirical
process at points `t a` is the normalized sum `n^{-1/2} ∑ᵢ (f_{t a} (xᵢ) - P f_{t a})ₐ`. -/
theorem marginal_empiricalProcess
    (hbdd : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|)) {ι : Type*} (t : ι → T)
    (n : ℕ) (x : Fin n → X) :
    BoundedFn.marginal t (empiricalProcess P f n x) =
      (√(n : ℝ))⁻¹ • ∑ i, (WithLp.toLp 2 (fun a ↦ f (t a) (x i)) -
        WithLp.toLp 2 (fun a ↦ ∫ y, f (t a) y ∂P)) := by
  ext a
  simp [empiricalProcess_apply hbdd, sqrt_mul_inv_mul_sum_sub]

/-- The class `f` is `P`-Donsker: its centred values `t ↦ f t x - P f_t` are bounded at every
point `x`, and its empirical process under the product measures `Pⁿ` converges weakly in the sense
of Hoffmann-Jørgensen to a tight Borel probability measure on `ℓ^∞(T)`. The boundedness clause
makes the empirical process its own path, and it holds for every class with a finite envelope and
bounded means `P f_t`. -/
structure IsDonsker (P : Measure X) (f : T → X → ℝ) : Prop where
  /-- The centred values of a Donsker class are bounded at every point. -/
  bddAbove : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|)
  /-- The empirical process of a Donsker class converges weakly to a tight probability measure. -/
  exists_tendstoInOuterDistribution : ∃ L : Measure (BoundedFn T), IsProbabilityMeasure L ∧
    IsTightMeasureSet {L} ∧
      TendstoInOuterDistribution (empiricalProcess P f) atTop L
        (fun n ↦ Measure.pi fun _ : Fin n ↦ P)

/-- The weak limit of the empirical process has the marginals of the Brownian bridge: if the
empirical process of a class of square-integrable functions, bounded after centring at every
point, converges weakly to a finite measure `L`, then each finite-dimensional marginal of `L` is
the centred Gaussian law with the covariance of the class. This combines the multivariate central
limit theorem for the marginals with uniqueness of weak limits. -/
private theorem map_marginal_eq_of_tendstoInOuterDistribution [IsProbabilityMeasure P]
    (hbdd : ∀ x, BddAbove (range fun t ↦ |f t x - ∫ y, f t y ∂P|)) (hf : ∀ t, MemLp (f t) 2 P)
    {L : Measure (BoundedFn T)} [IsFiniteMeasure L]
    (h : TendstoInOuterDistribution (empiricalProcess P f) atTop L
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P)) {m : ℕ} (t : Fin m → T) :
    L.map (BoundedFn.marginal t) =
      multivariateGaussian 0 (Matrix.of fun a b ↦ cov[f (t a), f (t b); P]) := by
  -- The vector of values at `t`, a square-integrable statistic.
  let s : X → EuclideanSpace ℝ (Fin m) := fun y ↦ WithLp.toLp 2 fun a ↦ f (t a) y
  have hs : MemLp s 2 P := MemLp.of_eval_piLp fun a ↦ hf (t a)
  have hmean : ∫ y, s y ∂P = WithLp.toLp 2 fun a ↦ ∫ y, f (t a) y ∂P := by
    ext a
    exact eval_integral_piLp (fun a ↦ (hf (t a)).integrable one_le_two) a
  have hcov : covMatrix (P.map s) = Matrix.of fun a b ↦ cov[f (t a), f (t b); P] := by
    ext a b
    rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop)
      hs.aestronglyMeasurable.aemeasurable]
    simp [s]
  -- The multivariate central limit theorem identifies the weak limit of the marginals.
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum_sub_pi s hs
    (HasLaw.id (μ := multivariateGaussian 0 (covMatrix (P.map s))))).tendstoInOuterDistribution
  rw [hmean] at hclt
  have hmarg := h.comp (BoundedFn.marginal t).continuous
  simp_rw [marginal_empiricalProcess hbdd] at hmarg
  rw [tendstoInOuterDistribution_unique hmarg hclt, hcov]

/-- **The limit of a Donsker class is its Brownian bridge.** If `f` is a Donsker class of
square-integrable functions, then every weak limit of its empirical process is the `P`-Brownian
bridge law of `f`. -/
theorem IsDonsker.isBrownianBridgeLaw [IsProbabilityMeasure P] (hD : IsDonsker P f)
    (hf : ∀ t, MemLp (f t) 2 P) {L : Measure (BoundedFn T)}
    (h : TendstoInOuterDistribution (empiricalProcess P f) atTop L
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P)) :
    IsBrownianBridgeLaw P f L := by
  have := h.isProbabilityMeasure
  obtain ⟨L₀, _, hL₀, h₀⟩ := hD.exists_tendstoInOuterDistribution
  obtain rfl := tendstoInOuterDistribution_unique h₀ h
  exact ⟨inferInstance, hL₀, fun m t ↦
    map_marginal_eq_of_tendstoInOuterDistribution hD.bddAbove hf h t⟩

/-- **A Donsker class is Glivenko–Cantelli in outer probability**: the uniform deviation
`sup_t |ℙₙ f_t - P f_t|` of the empirical means from the means tends to `0` in outer probability
under the product measures `Pⁿ`. -/
theorem IsDonsker.tendstoInProbability_iSup_abs [IsProbabilityMeasure P] (hD : IsDonsker P f) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun n x ↦ ⨆ t, |(n : ℝ)⁻¹ * ∑ i, f t (x i) - ∫ y, f t y ∂P|) atTop 0 := by
  obtain ⟨L, _, -, h⟩ := hD.exists_tendstoInOuterDistribution
  -- The norm of the empirical process is bounded in probability, and `n^{-1/2} → 0`.
  have hbdd := (h.comp continuous_norm).isBoundedInProbabilityAlong
  have hrate : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (_ : Fin n → X) ↦ (√(n : ℝ))⁻¹) atTop 0 :=
    TendstoInProbability.of_tendsto_center
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      fun ε hε ↦ by simp [not_le.2 hε]
  have hprod := hbdd.smul_tendstoInProbability_zero hrate
  rw [tendstoInProbability_iff_dist] at hprod ⊢
  intro ε hε
  refine (hprod ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext x
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [mem_ofPred_eq, mem_ofPred_eq, norm_empiricalProcess hD.bddAbove, smul_eq_mul,
    mul_right_comm, mul_inv_cancel₀ hs.ne', one_mul]

end TauCeti
