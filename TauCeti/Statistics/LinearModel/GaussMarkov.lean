/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Statistics.LinearModel.Aitken
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Estimable
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# The Gauss–Markov theorem

Let `Y = μ + ε`, where `ε` is white noise of variance `σ²` in a real inner product space `F`: it
has mean zero and covariance operator `σ²` times the identity, with no independence and no law
assumed. Let `L` be a subspace containing the mean `μ`, and `P_L` the orthogonal projection onto
it. The linear estimators `⟪b, Y⟫` that are unbiased for `⟪a, μ⟫` are those with `b - a ∈ Lᗮ`,
and the least-squares estimator `⟪a, P_L Y⟫ = ⟪P_L a, Y⟫` is one of them. The Gauss–Markov
theorem, here in the form of an identity, says that the variance of `⟪b, Y⟫` is that of the
least-squares estimator plus `σ² ‖b - P_L a‖²`. It is the white-noise case of Aitken's theorem.

For a linear map `B` agreeing with `A` on `L` the same holds for covariance operators: that of
`B Y` is that of `A P_L Y` plus `σ² C C†` with `C = B - A P_L`.

For a design `X : E →ₗ[ℝ] F` of any rank and `Y = X β + ε`, a functional `⟪c, β⟫` of the
parameter has an unbiased affine estimator exactly when it is estimable, `c = X† b` for some `b`.
Its value `⟪c, bh⟫` at any least-squares solution `bh` is then the best unbiased estimator. When
`X† X` is invertible, `bh - β` is centred with covariance operator `σ² (X† X)⁻¹`.

## Main results

* `TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_starProjection_add`: the
  Gauss–Markov identity, with the inequality `variance_inner_starProjection_le` and the equality
  case `variance_inner_eq_variance_inner_starProjection_iff`.
* `LinearMap.comp_adjoint_eq_add_of_eqOn`, `TauCeti.IsCenteredWithCovariance.comp_of_eqOn`: the
  operator form.
* `TauCeti.IsCenteredWithCovariance.exists_forall_integral_inner_add_const_eq_iff`: only
  estimable functionals have unbiased affine estimators.
* `TauCeti.IsCenteredWithCovariance.variance_inner_eq_variance_inner_isLeastSquares_add`: the
  Gauss–Markov identity for a design.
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

namespace LinearMap

variable {𝕜 F G : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- If the linear maps `A` and `B` agree on the subspace `L`, then
`B B† = (A P_L) (A P_L)† + (B - A P_L) (B - A P_L)†`. -/
theorem comp_adjoint_eq_add_of_eqOn {A B : F →ₗ[𝕜] G} {L : Submodule 𝕜 F}
    (hAB : Set.EqOn B A L) :
    B ∘ₗ B.adjoint =
      (A ∘ₗ L.starProjection.toLinearMap) ∘ₗ (A ∘ₗ L.starProjection.toLinearMap).adjoint +
        (B - A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (B - A ∘ₗ L.starProjection.toLinearMap).adjoint := by
  set p : F →ₗ[𝕜] F := L.starProjection.toLinearMap
  have hpp : p ∘ₗ p = p := L.starProjection_toLinearMap_comp_self
  have hpa : p.adjoint = p := L.starProjection_isSymmetric.adjoint_eq
  have hBp : B ∘ₗ p = A ∘ₗ p :=
    LinearMap.ext fun x ↦ hAB (L.starProjection_apply_mem x)
  -- The cross terms vanish: `B p B† = A p A† = A p B† = B p A†`.
  have hpB : p ∘ₗ B.adjoint = p ∘ₗ A.adjoint := by
    simpa only [adjoint_comp, hpa] using congrArg LinearMap.adjoint hBp
  have h₁ : A ∘ₗ p ∘ₗ p ∘ₗ A.adjoint = A ∘ₗ p ∘ₗ A.adjoint := by
    rw [← comp_assoc A.adjoint p p, hpp]
  have h₂ : B ∘ₗ p ∘ₗ A.adjoint = A ∘ₗ p ∘ₗ A.adjoint := by
    rw [← comp_assoc, hBp, comp_assoc]
  simp only [map_sub, adjoint_comp, hpa, comp_sub, sub_comp, comp_assoc, hpB, h₁, h₂]
  abel

end LinearMap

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
  rwa [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul,
    LinearMap.comp_adjoint_eq_add_of_eqOn hAB, smul_add] at hB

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
  simp_rw [h.integral_inner_add_add_const, ← LinearMap.adjoint_inner_left X]
  constructor
  · rintro ⟨b, t, H⟩
    have ht : t = 0 := by simpa using H 0
    exact ⟨b, ext_inner_right ℝ fun β ↦ by simpa [ht] using H β⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, 0, fun β ↦ add_zero _⟩

/-- **The least-squares estimator is unbiased.** If `bh` is a least-squares solution for the
observation `Y = X β + ε`, with `ε` centred, then the mean of the estimable functional `⟪X† a, bh⟫`
is `⟪X† a, β⟫`. The covariance operator of the errors is arbitrary. -/
theorem integral_inner_adjoint_isLeastSquares [IsProbabilityMeasure P] {S : F →ₗ[ℝ] F}
    (h : IsCenteredWithCovariance ε S P) (hbh : ∀ ω, X.IsLeastSquares (X β + ε ω) (bh ω)) (a : F) :
    ∫ ω, ⟪X.adjoint a, bh ω⟫ ∂P = ⟪X.adjoint a, β⟫ := by
  simp_rw [fun ω ↦ (hbh ω).inner_adjoint_eq_inner_starProjection a]
  rw [h.integral_inner_add, Submodule.inner_starProjection_left_eq_right,
    X.range.starProjection_eq_self_iff.2 ⟨β, rfl⟩, LinearMap.adjoint_inner_left]

/-- **The Gauss–Markov theorem for a design.** Let `Y = X β + ε` with `ε` white noise of variance
`σ²` and a design `X` of any rank, and let `bh` be a least-squares solution for `Y`. The linear
estimators that are unbiased for an estimable functional `⟪c, β⟫` are the `⟪b, Y⟫` with
`X† b = c`, and the variance of each is that of the least-squares estimator `⟪c, bh⟫` plus
`σ² ‖b - P b‖²`, where `P` is the projection onto the range of `X`. -/
theorem variance_inner_eq_variance_inner_isLeastSquares_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ ω, X.IsLeastSquares (X β + ε ω) (bh ω)) (b : F) :
    Var[fun ω ↦ ⟪b, X β + ε ω⟫; P] =
      Var[fun ω ↦ ⟪X.adjoint b, bh ω⟫; P] + σ ^ 2 * ‖b - X.range.starProjection b‖ ^ 2 := by
  simp_rw [fun ω ↦ (hbh ω).inner_adjoint_eq_inner_starProjection b]
  exact h.variance_inner_eq_variance_inner_starProjection_add (by simp) (X β)

/-- **Covariances of least-squares estimators.** Let `Y = X β + ε` with `ε` white noise of variance
`σ²`, and let `bh` be a least-squares solution for `Y`. The covariance of the estimable functionals
`⟪X† a, bh⟫` and `⟪X† a', bh⟫` is `σ² ⟪X† a, g⟫` for every solution `g` of `X† X g = X† a'`. -/
theorem covariance_inner_adjoint_isLeastSquares [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ ω, X.IsLeastSquares (X β + ε ω) (bh ω)) (a : F) {a' : F} {g : E}
    (hg : X.adjoint (X g) = X.adjoint a') :
    cov[fun ω ↦ ⟪X.adjoint a, bh ω⟫, fun ω ↦ ⟪X.adjoint a', bh ω⟫; P] =
      σ ^ 2 * ⟪X.adjoint a, g⟫ := by
  simp_rw [fun a ω ↦ (hbh ω).inner_adjoint_eq_inner_starProjection a]
  rw [h.covariance_inner_add, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
    ← LinearMap.isLeastSquares_iff_apply_eq_starProjection.1
      (LinearMap.isLeastSquares_iff_adjoint_apply.2 hg),
    Submodule.inner_starProjection_left_eq_right, X.range.starProjection_eq_self_iff.2 ⟨g, rfl⟩,
    LinearMap.adjoint_inner_left]

/-- **The covariance operator of the least-squares solution.** Let `Y = X β + ε` with `ε` white
noise of variance `σ²`, let `bh` be a least-squares solution for `Y`, and let `T` be the inverse
of `X† X`, which exists exactly when `X` is injective. Then `bh - β` is centred with covariance
operator `σ² T`. In particular `bh` is unbiased for `β`. -/
theorem isLeastSquares_sub (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P)
    (hbh : ∀ ω, X.IsLeastSquares (X β + ε ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    IsCenteredWithCovariance (fun ω ↦ bh ω - β) (σ ^ 2 • T) P := by
  -- The error of the least-squares solution is `T X† ε`.
  have hbh' : (fun ω ↦ bh ω - β) = fun ω ↦ (T ∘ₗ X.adjoint) (ε ω) := by
    funext ω
    have hn := LinearMap.isLeastSquares_iff_adjoint_apply.1 (hbh ω)
    rw [map_add, ← sub_eq_iff_eq_add', ← map_sub, ← map_sub] at hn
    rw [LinearMap.comp_apply, ← hn]
    exact (LinearMap.congr_fun hT _).symm
  -- Its covariance operator is `σ² T X† X T†`, and `T X† X = 1`, `T† = T`.
  have hT' : (X.adjoint ∘ₗ X) ∘ₗ T = LinearMap.id := (LinearMap.comp_eq_id_comm ℝ E).1 hT
  have hTa : T.adjoint = T := by
    have hadj : (X.adjoint ∘ₗ X) ∘ₗ T.adjoint = LinearMap.id := by
      simpa [LinearMap.adjoint_comp, LinearMap.comp_assoc] using congrArg LinearMap.adjoint hT
    calc T.adjoint = (T ∘ₗ X.adjoint ∘ₗ X) ∘ₗ T.adjoint := by rw [hT, LinearMap.id_comp]
      _ = T := by rw [LinearMap.comp_assoc, hadj, LinearMap.comp_id]
  have hcomp := h.comp (T ∘ₗ X.adjoint)
  rw [← hbh'] at hcomp
  convert hcomp using 1
  rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint, hTa, LinearMap.comp_assoc, ← LinearMap.comp_assoc T X, hT',
    LinearMap.comp_id]

end Design

end TauCeti.IsCenteredWithCovariance
