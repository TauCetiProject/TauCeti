/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Statistics.LinearModel.Aitken
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Estimable
import TauCeti.Analysis.InnerProductSpace.Projection.CompAdjoint
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The Gauss–Markov theorem

Let `Y = μ + ε`, where `ε` is white noise of variance `σ²` in a real inner product space `F`: it
has mean zero and covariance operator `σ²` times the identity, with no independence and no law
assumed. Let `L` be a subspace containing the mean `μ`, and `P_L` the orthogonal projection onto
it. The linear estimators `⟪b, Y⟫` that are unbiased for `⟪a, μ⟫` are those with `b - a ∈ Lᗮ`,
and the least-squares estimator `⟪a, P_L Y⟫ = ⟪P_L a, Y⟫` is one of them. The Gauss–Markov
theorem, here in the form of an identity, says that the variance of `⟪b, Y⟫` is that of the
least-squares estimator plus `σ² ‖b - P_L a‖²`. It is the white-noise case of Aitken's theorem.

For a linear map `B` agreeing with `A` on `L`, between finite-dimensional spaces, the same holds
for covariance operators: that of `B Y` is that of `A P_L Y` plus `σ² C C†` with `C = B - A P_L`,
and the two are equal exactly when `σ = 0` or `B = A P_L`.

For a design `X : E →ₗ[ℝ] F` between finite-dimensional spaces, of any rank, and
`Y = X β + ε`, a functional `⟪c, β⟫` of the parameter has an unbiased affine estimator exactly
when it is estimable, `c = X† b` for some `b`. Its value `⟪c, bh⟫` at any least-squares
solution `bh` is then the best linear unbiased estimator, and for `c = X† a`, `c' = X† a'` the
covariance of `⟪c, bh⟫` and `⟪c', bh⟫` is `σ² ⟪P a, P a'⟫`, where `P` is the projection onto the
range of `X`. When `X† X` is invertible, `bh - β` is centred with covariance operator
`σ² (X† X)⁻¹`. The least-squares solution only needs to be one almost surely.

## Main results

* `TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_starProjection_add`: the
  Gauss–Markov identity, with the inequality `variance_inner_starProjection_le` and the equality
  case `variance_inner_eq_variance_inner_starProjection_iff`.
* `TauCeti.IsCenteredWithCovariance.comp_of_eqOn`: the operator form, with the equality case
  `TauCeti.IsCenteredWithCovariance.comp_iff_of_eqOn`.
* `TauCeti.IsCenteredWithCovariance.exists_forall_integral_inner_add_const_eq_iff`: only
  estimable functionals have unbiased affine estimators.
* `TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_isLeastSquares_add`: the
  Gauss–Markov identity for a design.
* `TauCeti.IsCenteredWithCovariance.covariance_inner_adjoint_isLeastSquares`: covariances of
  least-squares estimators.
* `TauCeti.IsCenteredWithCovariance.isLeastSquares_sub`: the covariance operator of the
  least-squares solution.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §§3.1–3.2, for a design of full column rank.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, §21.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Measure Ω} {ε : Ω → F} {σ : ℝ}

/-! ### The Gauss–Markov theorem for a subspace -/

section Subspace

variable [IsProbabilityMeasure P] {L : Submodule ℝ F} [L.HasOrthogonalProjection] {a b : F}

/-- **The Gauss–Markov theorem.** Let `Y = μ + ε` with `ε` white noise of variance `σ²`. If
`b - a ∈ Lᗮ`, so that `⟪b, Y⟫` is unbiased for `⟪a, μ⟫` on `L`, then the variance of `⟪b, Y⟫` is
the variance of the least-squares estimator `⟪P_L a, Y⟫` plus `σ² ‖b - P_L a‖²`. -/
theorem variance_inner_eq_variance_inner_starProjection_add
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] =
      Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] + σ ^ 2 * ‖b - L.starProjection a‖ ^ 2 := by
  have hb' : b - L.starProjection a ∈ Lᗮ := by
    simpa using Lᗮ.add_mem hb (L.sub_starProjection_mem_orthogonal a)
  have hS : (σ ^ 2 • LinearMap.id : F →ₗ[ℝ] F) (L.starProjection a) ∈ L :=
    L.smul_mem _ (L.starProjection_apply_mem a)
  rw [h.variance_inner_eq_add_of_apply_mem hS hb' μ, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **The Gauss–Markov inequality.** For white noise, the least-squares estimator `⟪P_L a, Y⟫` has
the least variance among the linear estimators `⟪b, Y⟫` that are unbiased for `⟪a, μ⟫` on `L`. -/
theorem variance_inner_starProjection_le
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ≤ Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] := by
  rw [h.variance_inner_eq_variance_inner_starProjection_add hb μ, le_add_iff_nonneg_right]
  positivity

/-- **The equality case of the Gauss–Markov theorem.** For white noise of variance `σ²`, a linear
estimator `⟪b, Y⟫` that is unbiased for `⟪a, μ⟫` on `L` has the variance of the least-squares
estimator exactly when `σ = 0` or `b = P_L a`. -/
theorem variance_inner_eq_variance_inner_starProjection_iff
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (hb : b - a ∈ Lᗮ) (μ : F) :
    Var[fun ω ↦ ⟪b, μ + ε ω⟫; P] = Var[fun ω ↦ ⟪L.starProjection a, μ + ε ω⟫; P] ↔
      σ = 0 ∨ b = L.starProjection a := by
  rw [h.variance_inner_eq_variance_inner_starProjection_add hb μ, add_eq_left, mul_eq_zero]
  simp [sub_eq_zero]

end Subspace

/-! ### The operator form -/

/-- **The operator form of the Gauss–Markov theorem.** Let `ε` be white noise of variance `σ²`,
and let the linear maps `A` and `B` agree on the subspace `L`. The covariance operator of `B ε` is
that of `A P_L ε`, which is `σ² (A P_L) (A P_L)†`, plus the positive semidefinite operator
`σ² (B - A P_L) (B - A P_L)†`. -/
theorem comp_of_eqOn {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {A B : F →ₗ[ℝ] G}
    {L : Submodule ℝ F} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
      (σ ^ 2 • ((A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (A ∘ₗ L.starProjection.toLinearMap).adjoint) +
        σ ^ 2 • ((B - A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (B - A ∘ₗ L.starProjection.toLinearMap).adjoint)) P := by
  have hB := h.comp B
  rwa [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, hAB.comp_adjoint_eq_add,
    smul_add] at hB

/-- **The equality case of the operator form.** Let `ε` be white noise of variance `σ²`, and let
the linear maps `A` and `B` agree on the subspace `L`. Then `B ε` has the covariance operator
`σ² (A P_L) (A P_L)†` of `A P_L ε` exactly when `σ = 0` or `B = A P_L`. -/
theorem comp_iff_of_eqOn {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {A B : F →ₗ[ℝ] G}
    {L : Submodule ℝ F} (hAB : Set.EqOn B A L) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω))
        (σ ^ 2 • ((A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (A ∘ₗ L.starProjection.toLinearMap).adjoint)) P ↔
      σ = 0 ∨ B = A ∘ₗ L.starProjection.toLinearMap := by
  have hB := h.comp B
  rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul] at hB
  refine ⟨fun h' ↦ or_iff_not_imp_left.2 fun hσ ↦ ?_, ?_⟩
  · exact hAB.comp_adjoint_eq_iff.1 ((smul_right_inj (pow_ne_zero 2 hσ)).1 (hB.unique h'))
  · rintro (rfl | rfl)
    · simpa using hB
    · exact hB

/-! ### Linear models given by a design -/

section Design

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {X : E →ₗ[ℝ] F} {β : E} {bh : Ω → E}

/-- **Only estimable functionals have unbiased affine estimators.** For a design `X` and a centred
error `ε`, some affine function of `Y = X β + ε` has mean `⟪c, β⟫` for every parameter `β` exactly
when `c` lies in the range of the adjoint of `X`. -/
theorem exists_forall_integral_inner_add_const_eq_iff [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) {c : E} :
    (∃ (b : F) (t : ℝ), ∀ β, ∫ ω, (⟪b, X β + ε ω⟫ + t) ∂P = ⟪c, β⟫) ↔ c ∈ X.adjoint.range := by
  simp_rw [h.integral_inner_add_add_const, X.mem_range_adjoint_iff_exists_inner_apply_eq c]
  constructor
  · rintro ⟨b, t, H⟩
    have ht : t = 0 := by simpa using H 0
    exact ⟨b, fun β ↦ by simpa [ht] using H β⟩
  · rintro ⟨b, H⟩
    exact ⟨b, 0, fun β ↦ by rw [add_zero, H]⟩

/-- **The least-squares estimator is unbiased.** If `bh` is almost surely a least-squares solution
for the observation `Y = X β + ε`, with `ε` centred, then the mean of the estimable functional
`⟪X† a, bh⟫` is `⟪X† a, β⟫`. The covariance operator of the errors is arbitrary. -/
theorem integral_inner_adjoint_isLeastSquares [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω))
    (a : F) : ∫ ω, ⟪X.adjoint a, bh ω⟫ ∂P = ⟪X.adjoint a, β⟫ := by
  rw [integral_congr_ae (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a),
    h.integral_inner_add, Submodule.inner_starProjection_left_eq_right,
    X.range.starProjection_eq_self_iff.2 ⟨β, rfl⟩, LinearMap.adjoint_inner_left]

/-- **The Gauss–Markov theorem for a design.** Let `Y = X β + ε` with `ε` white noise of variance
`σ²` and a design `X` of any rank, and let `bh` be almost surely a least-squares solution for `Y`.
The linear estimators that are unbiased for an estimable functional `⟪c, β⟫` are the `⟪b, Y⟫` with
`X† b = c`, and the variance of each is that of the least-squares estimator `⟪c, bh⟫` plus
`σ² ‖b - P b‖²`, where `P` is the projection onto the range of `X`. -/
theorem variance_inner_eq_variance_inner_isLeastSquares_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (b : F) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫; P] =
      Var[fun ω ↦ ⟪X.adjoint b, bh ω⟫; P] + σ ^ 2 * ‖b - X.range.starProjection b‖ ^ 2 := by
  rw [variance_congr (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection b)]
  exact h.variance_inner_eq_variance_inner_starProjection_add (by simp) (X β)

/-- **Covariances of least-squares estimators.** Let `Y = X β + ε` with `ε` white noise of variance
`σ²`, and let `bh` be almost surely a least-squares solution for `Y`. The covariance of the
estimable functionals `⟪X† a, bh⟫` and `⟪X† a', bh⟫` is `σ² ⟪P a, P a'⟫`, where `P` is the
projection onto the range of `X`. -/
theorem covariance_inner_adjoint_isLeastSquares [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (a a' : F) :
    cov[fun ω ↦ ⟪X.adjoint a, bh ω⟫, fun ω ↦ ⟪X.adjoint a', bh ω⟫; P] =
      σ ^ 2 * ⟪X.range.starProjection a, X.range.starProjection a'⟫ := by
  rw [TauCeti.covariance_congr_ae
      (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a)
      (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection a'),
    h.covariance_inner_add, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]

/-- **Covariances of least-squares estimators, by the normal equations.** Let `Y = X β + ε` with
`ε` white noise of variance `σ²`, and let `bh` be almost surely a least-squares solution for `Y`.
The covariance of the estimable functionals `⟪X† a, bh⟫` and `⟪X† a', bh⟫` is `σ² ⟪X† a, g⟫` for
every solution `g` of `X† X g = X† a'`. -/
theorem covariance_inner_adjoint_isLeastSquares_of_adjoint_apply_eq [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) (a : F) {a' : F} {g : E}
    (hg : X.adjoint (X g) = X.adjoint a') :
    cov[fun ω ↦ ⟪X.adjoint a, bh ω⟫, fun ω ↦ ⟪X.adjoint a', bh ω⟫; P] =
      σ ^ 2 * ⟪X.adjoint a, g⟫ := by
  rw [h.covariance_inner_adjoint_isLeastSquares hbh,
    ← LinearMap.isLeastSquares_iff_apply_eq_starProjection.1
      (LinearMap.isLeastSquares_iff_adjoint_apply.2 hg),
    Submodule.inner_starProjection_left_eq_right, X.range.starProjection_eq_self_iff.2 ⟨g, rfl⟩,
    LinearMap.adjoint_inner_left]

/-- For arbitrary noise covariance, the estimation error is centred with covariance
transported by the map `T X†` from observations to the parameter space. -/
theorem isLeastSquares_sub_of_covariance {S : F →ₗ[ℝ] F} (h : IsCenteredWithCovariance ε S P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ bh ω - β)
      ((T ∘ₗ X.adjoint) ∘ₗ S ∘ₗ (T ∘ₗ X.adjoint).adjoint) P := by
  -- The error of the least-squares solution is `T X† ε`.
  have hbh' : (fun ω ↦ (T ∘ₗ X.adjoint) (ε ω)) =ᵐ[P] fun ω ↦ bh ω - β := by
    filter_upwards [hbh] with ω hω
    have hn := LinearMap.isLeastSquares_iff_adjoint_apply.1 hω
    rw [map_add, ← sub_eq_iff_eq_add', ← map_sub, ← map_sub] at hn
    rw [LinearMap.comp_apply, ← hn]
    exact LinearMap.congr_fun hT _
  exact (h.comp (T ∘ₗ X.adjoint)).congr_ae hbh'

/-- The vector least-squares estimate is unbiased for centred noise with any covariance. -/
theorem integral_isLeastSquares [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    ∫ ω, bh ω ∂P = β :=
  (h.isLeastSquares_sub_of_covariance hbh hT).integral_eq_of_sub

/-- **The covariance operator of the least-squares solution.** Let `Y = X β + ε` with `ε` white
noise of variance `σ²`, let `bh` be almost surely a least-squares solution for `Y`, and let `T` be
the inverse of `X† X`, which exists exactly when `X` is injective. Then `bh - β` is centred with
covariance operator `σ² T`. When `P` is a probability measure, `bh` is therefore unbiased for
`β`. -/
theorem isLeastSquares_sub (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ bh ω - β) (σ ^ 2 • T) P := by
  -- Its covariance operator is `σ² T X† X T†`, and `X† X T† = 1`.
  have hadj : X.adjoint ∘ₗ X ∘ₗ T.adjoint = LinearMap.id := by
    simpa [LinearMap.adjoint_comp, LinearMap.comp_assoc] using congrArg LinearMap.adjoint hT
  simpa [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc, hadj] using
    h.isLeastSquares_sub_of_covariance hbh hT

/-- The covariance bilinear form of a least-squares solution under second-order white
noise. No independence or Gaussian assumption is required. -/
theorem covarianceBilin_isLeastSquares [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) (a b : E) :
    covarianceBilin (P.map bh) a b = σ ^ 2 * ⟪a, T b⟫ := by
  simpa only [LinearMap.smul_apply, inner_smul_right] using
    (h.isLeastSquares_sub hbh hT).covarianceBilin_map_of_sub a b

/-- The explicit inverse-Gram estimator is unbiased for every centred noise covariance. -/
theorem integral_ringInverse_adjoint [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) (hX : Function.Injective X) (β : E) :
    ∫ ω, Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + ε ω)) ∂P = β :=
  h.integral_isLeastSquares
    (.of_forall fun ω ↦ LinearMap.isLeastSquares_ringInverse_adjoint hX (X β + ε ω))
    (LinearMap.ringInverse_adjoint_comp_self_comp hX)

/-- Covariance of any almost-sure least-squares solution for an injective design
and white noise, expressed using the inverse of the Gram operator. -/
theorem covarianceBilin_isLeastSquares_ringInverse [IsProbabilityMeasure P]
    [MeasurableSpace E] [BorelSpace E] (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hX : Function.Injective X) (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + ε ω) (bh ω))
    (a b : E) :
    covarianceBilin (P.map bh) a b = σ ^ 2 * ⟪a, Ring.inverse (X.adjoint ∘ₗ X) b⟫ :=
  h.covarianceBilin_isLeastSquares hbh (LinearMap.ringInverse_adjoint_comp_self_comp hX) a b

/-- Covariance of the explicit inverse-Gram estimator under second-order white noise. -/
theorem covarianceBilin_ringInverse_adjoint [IsProbabilityMeasure P] [MeasurableSpace E]
    [BorelSpace E] (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hX : Function.Injective X) (β a b : E) :
    covarianceBilin (P.map fun ω ↦ Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + ε ω)))
        a b = σ ^ 2 * ⟪a, Ring.inverse (X.adjoint ∘ₗ X) b⟫ :=
  h.covarianceBilin_isLeastSquares_ringInverse hX
    (.of_forall fun ω ↦ LinearMap.isLeastSquares_ringInverse_adjoint hX (X β + ε ω)) a b

end Design

end TauCeti.IsCenteredWithCovariance
