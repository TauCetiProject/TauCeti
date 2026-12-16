/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.Probability.Moments.SecondOrder
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.OrthogonalTranslate

/-!
# Aitken's theorem: best linear unbiased estimation with correlated errors

Let `Y = μ + ε`, where the error `ε` has mean zero and covariance operator `S` in a real inner
product space `F`, and the mean `μ` lies in a subspace `L`. The functional `⟪a, μ⟫` of the mean
is estimated by an affine function `⟪b, Y⟫ + t` of the observation. This is unbiased for every
`μ ∈ L` exactly when `t = 0` and `b - a ∈ Lᗮ`, so the unbiased affine estimators are the `⟪b, Y⟫`
with `b` in the translate `a + Lᗮ`.

Aitken's theorem says that, when `F` is finite-dimensional, this translate contains a vector `b₀`
with `S b₀ ∈ L`, and that the variance of every unbiased `⟪b, Y⟫` exceeds that of `⟪b₀, Y⟫` by
`⟪b - b₀, S (b - b₀)⟫`. The covariance operator may be singular. So `⟪b₀, Y⟫` is a best linear
unbiased estimator: it has least variance among the unbiased affine estimators. When `L` has an
orthogonal projection, for instance when `F` is finite-dimensional, an unbiased linear estimator
`⟪b, Y⟫` has least variance exactly when `S b ∈ L`, and the least-squares estimators `⟪P_L a, Y⟫`
all have least variance exactly when `S` maps `L` into itself. It does so for compound-symmetric
errors, with equal variances and equal correlations, and the line of constant vectors. Two
unbiased linear estimators of least variance agree almost surely.

## Main results

* `TauCeti.IsCenteredWithCovariance.forall_integral_inner_add_add_const_eq_iff`: the unbiased
  affine estimators, using the mean
  `TauCeti.IsCenteredWithCovariance.integral_inner_add_add_const` of an affine estimator.
* `TauCeti.IsCenteredWithCovariance.exists_forall_variance_inner_eq_add`: Aitken's theorem.
* `TauCeti.IsCenteredWithCovariance.forall_variance_inner_le_iff_apply_mem`: the criterion for
  least variance.
* `TauCeti.IsCenteredWithCovariance.inner_ae_eq_inner_of_apply_mem`: almost sure uniqueness.
* `TauCeti.IsCenteredWithCovariance.forall_variance_inner_starProjection_le_iff`: when least
  squares is best.

The coefficient vector `b₀` is unique when the kernel of `S` meets `Lᗮ` only in zero, for instance
when `S` is injective, by
`LinearMap.IsPositive.existsUnique_sub_mem_orthogonal_apply_mem`.

## References

* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the
  Royal Society of Edinburgh 55 (1935), 42–48.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, §21.3,
  eqs. (21.19)–(21.26), for an invertible covariance matrix and a design of full column rank.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {S : F →ₗ[ℝ] F} {L : Submodule ℝ F}

/-! ### Unbiased estimators -/

/-- **The unbiased affine estimators.** For a centred error `ε` and a subspace `L`, the affine
function `⟪b, Y⟫ + t` of the observation `Y = μ + ε` has mean `⟪a, μ⟫` for every `μ ∈ L` exactly
when `t = 0` and `b - a ∈ Lᗮ`. -/
theorem forall_integral_inner_add_add_const_eq_iff (h : IsCenteredWithCovariance ε S P)
    {a b : F} {t : ℝ} :
    (∀ μ ∈ L, ∫ ω, (⟪b, μ + ε ω⟫ + t) ∂P = ⟪a, μ⟫) ↔ t = 0 ∧ b - a ∈ Lᗮ := by
  simp_rw [h.integral_inner_add_add_const, Submodule.mem_orthogonal', inner_sub_left, sub_eq_zero]
  refine ⟨fun H ↦ ?_, fun ⟨ht, H⟩ μ hμ ↦ by rw [ht, add_zero, H μ hμ]⟩
  have ht : t = 0 := by simpa using H 0 L.zero_mem
  exact ⟨ht, fun μ hμ ↦ by simpa [ht] using H μ hμ⟩

/-! ### Aitken's theorem -/

/-- If `S b₀ ∈ L`, then the variance of `⟪b, Y⟫`, for any `b` with `b - b₀ ∈ Lᗮ`, is the variance
of `⟪b₀, Y⟫` plus `⟪b - b₀, S (b - b₀)⟫`, where `Y = μ + ε` and `S` is the covariance operator of
`ε`. -/
theorem variance_inner_eq_add_of_apply_mem (h : IsCenteredWithCovariance ε S P) {b₀ b : F}
    (hb₀ : S b₀ ∈ L) (hb : b - b₀ ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
      Var[fun ω ↦ ⟪b₀, μ + ε ω⟫; P] + ⟪b - b₀, S (b - b₀)⟫ := by
  rw [h.variance_inner_add, h.variance_inner_add,
    h.isSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal hb₀ hb]

/-- **Aitken's theorem.** Let `ε` be a centred error with covariance operator `S`, possibly
singular, in a finite-dimensional space, let `L` be a subspace and `a`, `μ` vectors, and put
`Y = μ + ε`. There is a `b₀` with
`b₀ - a ∈ Lᗮ` and `S b₀ ∈ L` such that the variance of `⟪b, Y⟫`, for every `b` with
`b - a ∈ Lᗮ`, is the variance of `⟪b₀, Y⟫` plus `⟪b - b₀, S (b - b₀)⟫`. -/
theorem exists_forall_variance_inner_eq_add [FiniteDimensional ℝ F]
    (h : IsCenteredWithCovariance ε S P) (L : Submodule ℝ F) (a μ : F) :
    ∃ b₀, b₀ - a ∈ Lᗮ ∧ S b₀ ∈ L ∧ ∀ b, b - a ∈ Lᗮ →
      Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
        Var[fun ω ↦ ⟪b₀, μ + ε ω⟫; P] + ⟪b - b₀, S (b - b₀)⟫ := by
  obtain ⟨b₀, ha, hb₀⟩ := h.isPositive.exists_sub_mem_orthogonal_apply_mem L a
  exact ⟨b₀, ha, hb₀, fun b hb ↦
    h.variance_inner_eq_add_of_apply_mem hb₀ (by simpa using Lᗮ.sub_mem hb ha) μ⟩

/-- **The criterion for least variance.** Let `Y = μ + ε`, where `ε` is centred with covariance
operator `S`, and let `L` be a subspace with an orthogonal projection, for instance any subspace of
a finite-dimensional space. The estimator `⟪b, Y⟫` has least variance among the `⟪b', Y⟫` with
`b' - b ∈ Lᗮ`, which are the linear estimators with the same mean as `⟪b, Y⟫` for every mean
vector in `L`, exactly when `S b ∈ L`. -/
theorem forall_variance_inner_le_iff_apply_mem [L.HasOrthogonalProjection]
    (h : IsCenteredWithCovariance ε S P) {b : F} (μ : F) :
    (∀ b', b' - b ∈ Lᗮ → Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] ≤ Var[fun ω ↦ ⟪b', μ + ε ω⟫; P]) ↔
      S b ∈ L := by
  constructor
  · intro H
    -- Testing `b + t • v` for `v ∈ Lᗮ` gives `0 ≤ t² ⟪v, S v⟫ + 2 t ⟪v, S b⟫` for all `t`, so
    -- `⟪v, S b⟫ = 0`.
    rw [← L.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro v hv
    have hq (t : ℝ) : 0 ≤ ⟪v, S v⟫ * (t * t) + (2 * ⟪v, S b⟫) * t + 0 := by
      have hle := H (b + t • v) (by simpa using Lᗮ.smul_mem t hv)
      rw [h.variance_inner_add, h.variance_inner_add, map_add, map_smul] at hle
      have hvb : ⟪b, S v⟫ = ⟪v, S b⟫ := by rw [← h.isSymmetric, real_inner_comm]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hvb] at hle
      linarith
    have hd := discrim_le_zero hq
    rw [discrim, mul_zero, sub_zero] at hd
    rw [real_inner_comm]
    nlinarith [sq_nonneg ⟪v, S b⟫]
  · intro hb b' hb'
    rw [h.variance_inner_eq_add_of_apply_mem hb hb' μ, le_add_iff_nonneg_right]
    exact h.isPositive.inner_nonneg_right _

omit [IsProbabilityMeasure P] in
/-- **Almost sure uniqueness of the best linear unbiased estimator.** Let `Y = μ + ε` with
`μ ∈ L` and `ε` centred with covariance operator `S`. If `b - b' ∈ Lᗮ` and both `S b` and `S b'`
lie in `L`, then `⟪b, Y⟫ = ⟪b', Y⟫` almost surely. -/
theorem inner_ae_eq_inner_of_apply_mem (h : IsCenteredWithCovariance ε S P) {b b' μ : F}
    (hμ : μ ∈ L) (hb : S b ∈ L) (hb' : S b' ∈ L) (hbb' : b - b' ∈ Lᗮ) :
    (fun ω ↦ ⟪b, μ + ε ω⟫) =ᵐ[P] fun ω ↦ ⟪b', μ + ε ω⟫ := by
  -- The coordinate `⟪b - b', ε⟫` has second moment `⟪b - b', S (b - b')⟫ = 0`.
  have h0 : ∫ ω, ⟪b - b', ε ω⟫ ^ 2 ∂P = 0 := by
    rw [← h.inner_apply_self, map_sub, h.isPositive.apply_eq_of_sub_mem_orthogonal hb hb' hbb',
      sub_self, inner_zero_right]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (h.memLp_inner (b - b')).integrable_sq).1 h0
  filter_upwards [hae] with ω hω
  rw [← sub_eq_zero, ← inner_sub_left, inner_add_right,
    Submodule.inner_left_of_mem_orthogonal hμ hbb', zero_add]
  exact sq_eq_zero_iff.1 hω

/-- **When least squares is best.** Let `Y = μ + ε`, where `ε` is centred with covariance operator
`S`, and let `L` be a subspace with an orthogonal projection, for instance any subspace of a
finite-dimensional space. The least-squares estimator `⟪P_L a, Y⟫` has least variance among the
unbiased linear estimators `⟪b, Y⟫`, `b - a ∈ Lᗮ`, for every `a`, exactly when `S` maps `L` into
itself. -/
theorem forall_variance_inner_starProjection_le_iff [L.HasOrthogonalProjection]
    (h : IsCenteredWithCovariance ε S P) (μ : F) :
    (∀ a b, b - a ∈ Lᗮ → Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ≤
        Var[fun ω ↦ ⟪b, μ + ε ω⟫; P]) ↔ L ∈ Module.End.invtSubmodule S := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · intro H m hm
    refine (h.forall_variance_inner_le_iff_apply_mem μ).1 fun b hb ↦ ?_
    simpa [L.starProjection_eq_self_iff.2 hm] using H m b hb
  · intro H a b hb
    refine (h.forall_variance_inner_le_iff_apply_mem μ).2
      (H _ (L.starProjection_apply_mem a)) b ?_
    simpa using Lᗮ.add_mem hb (L.sub_starProjection_mem_orthogonal a)

end TauCeti.IsCenteredWithCovariance
