/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.HadamardDeriv
public import TauCeti.MeasureTheory.Integral.OuterIntegral.Mapping

/-!
# The functional delta method

A Hadamard derivative transports a weak limit of scaled estimation errors to a weak limit for
a functional of the estimator. For example, the empirical distribution function takes values
in a nonseparable space of bounded functions. A quantile functional need only be differentiable
tangentially to a set carrying the limit law of the empirical process.

* `TauCeti.tendstoInOuterDistribution_functional_delta_method` gives the transformed law and
  the linear approximation with a remainder tending to zero in outer probability.
* `TauCeti.tendstoInDistribution_functional_delta_method` gives convergence in distribution
  when the transformed statistics are almost everywhere measurable.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, 1998, Theorem 20.8, p. 297.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*,
  second edition, 2023, Theorem 3.10.4, p. 520.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace TauCeti

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [OpensMeasurableSpace D] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {T : ∀ n, Ω n → D} {θ : D} {r : ℕ → ℝ}
  {φ : D → F} {dom D₀ : Set D} {φ' : D →L[ℝ] F} {L : Measure D} [IsProbabilityMeasure L]

/-- **Functional delta method.** If `r n • (T n - θ)` converges weakly to a law concentrated
on a separable subset of the tangent set, the scaled errors of the functional converge weakly
to the image law under the Hadamard derivative. Their difference from the linear approximation
tends to zero in outer probability. Neither the estimator nor its image need be measurable. -/
theorem tendstoInOuterDistribution_functional_delta_method (hr : Tendsto r atTop atTop)
    (hdom : ∀ n, ∀ᵐ ω ∂μ n, T n ω ∈ dom) (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ)
    (hsep : ∃ S ⊆ D₀, IsSeparable S ∧ ∀ᵐ x ∂L, x ∈ S)
    (h : TendstoInOuterDistribution (fun n ω ↦ r n • (T n ω - θ)) atTop L μ) :
    TendstoInOuterDistribution (fun n ω ↦ r n • (φ (T n ω) - φ θ)) atTop (L.map φ') μ ∧
      TendstoInProbability μ
        (fun n ω ↦ r n • (φ (T n ω) - φ θ) - φ' (r n • (T n ω - θ))) atTop 0 := by
  obtain ⟨S, hsub, hS, hL⟩ := hsep
  let A (n : ℕ) := {u : D | θ + (r n)⁻¹ • u ∈ dom}
  let g (n : ℕ) (u : D) := r n • (φ (θ + (r n)⁻¹ • u) - φ θ) - φ' u
  have hA (n : ℕ) : ∀ᵐ ω ∂μ n, r n • (T n ω - θ) ∈ A n := by
    filter_upwards [hdom n] with ω hω
    by_cases hn : r n = 0
    · simp [A, hn, hφ.mem]
    · simp [A, inv_smul_smul₀ hn, hω]
  -- The reciprocal rate is a positive step size after discarding an initial segment.
  have hg (x : D) (hx : x ∈ S) (u : ℕ → D) (hu : ∀ n, u n ∈ A n)
      (hux : Tendsto u atTop (𝓝 x)) : Tendsto (fun n ↦ g n (u n)) atTop (𝓝 0) := by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hr.eventually (eventually_gt_atTop 0))
    rw [← tendsto_add_atTop_iff_nat k]
    have hv := (tendsto_add_atTop_iff_nat k).2 hux
    have ht := (tendsto_add_atTop_iff_nat k).2 (tendsto_inv_atTop_zero.comp hr)
    have hd := hφ.tendsto (fun n ↦ inv_pos.2 (hk (n + k) (Nat.le_add_left _ _))) ht hv
      (hsub hx) (fun n ↦ hu (n + k))
    simpa only [g, Function.comp_apply, inv_inv, sub_self] using
      hd.sub ((φ'.continuous.tendsto x).comp hv)
  have hzero := (h.aemeasurable_and_comp_of_tendsto hA hS hL (g := g) (f := fun _ ↦ 0) hg).2
  rw [Measure.map_const, measure_univ, one_smul, tendstoInOuterDistribution_dirac_iff] at hzero
  have heq (n : ℕ) (ω : Ω n) : g n (r n • (T n ω - θ)) =
      r n • (φ (T n ω) - φ θ) - φ' (r n • (T n ω - θ)) := by
    by_cases hn : r n = 0
    · simp [g, hn]
    · simp [g, inv_smul_smul₀ hn]
  simp_rw [heq] at hzero
  refine ⟨(h.comp φ'.continuous).of_tendstoInProbability_dist ?_, hzero⟩
  simpa [tendstoInProbability_iff_dist, dist_eq_norm] using hzero

/-- The functional delta method in Mathlib's sense of convergence in distribution, assuming
only almost everywhere measurability of the transformed statistics. -/
theorem tendstoInDistribution_functional_delta_method (hr : Tendsto r atTop atTop)
    (hdom : ∀ n, ∀ᵐ ω ∂μ n, T n ω ∈ dom) (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ)
    (hsep : ∃ S ⊆ D₀, IsSeparable S ∧ ∀ᵐ x ∂L, x ∈ S)
    (h : TendstoInOuterDistribution (fun n ω ↦ r n • (T n ω - θ)) atTop L μ)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ φ (T n ω)) (μ n)) :
    TendstoInDistribution (fun n ω ↦ r n • (φ (T n ω) - φ θ)) atTop id μ (L.map φ') := by
  refine (tendstoInOuterDistribution_iff_tendstoInDistribution ?_).1
    (tendstoInOuterDistribution_functional_delta_method hr hdom hφ hsep h).1
  exact fun n ↦ ((hmeas n).sub_const _).const_smul _

end TauCeti
