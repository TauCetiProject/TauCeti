/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Multiplier.Rep
public import TauCeti.RepresentationTheory.SU11.CircleModel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The principal series of `SU(1,1)` on `L²` of the circle

For `τ ∈ ℂ` and `e ∈ {0, 1}` the principal-series action
`(T(g) f)(θ) = α(g, θ) f(circleAct g θ)` of `TauCeti.SU11.principalAction`, with the multiplier
`α(g, θ) = |u|^{2τ} (u / |u|)^e`, `u = b e^{iθ} + conj a`, is realized by bounded operators on
`L²` of the circle `ℝ / 2πℤ` with its Haar probability measure, and the resulting
representation `TauCeti.SU11.principalSeries τ e` has continuous orbit maps. It is unitary
exactly on the line `Re τ = -1/2`, the adjoint of `T_{(τ, e/2)}(g)` is
`T_{(-conj τ - 1, e/2)}(g⁻¹)`, and the characters `e^{inθ}` are weight vectors of the rotations.

The Haar probability measure of the circle is quasi-invariant under the left action
`g • θ = circleAct g⁻¹ θ`, with density `|u|⁻²`, and `|α(g, θ)| = |u|^{2 Re τ}`. On the line
`Re τ = -1/2` the unitarity criterion `|α|² = ρ` for multiplier representations therefore gives a
unitary realization; for general `τ` the multiplier differs from one on that line by the factor
`|u|^{2 Re τ + 1}`, which is bounded on the circle, locally uniformly in `g`. The orbit maps are
continuous on continuous functions, which are dense in `L²`, and the local bound extends the
continuity to all of `L²`.

## Main definitions

* `TauCeti.SU11.IsPrincipalSeriesRealization τ e U`: the representation `U` on `L²` agrees almost
  everywhere with the pointwise formula and has continuous orbit maps.
* `TauCeti.SU11.principalSeries τ e`: the principal series `T_{(τ, e/2)}` on `L²` of the circle.

## Main results

* `TauCeti.SU11.exists_principalSeries`: for every `τ` and `e` a realization exists.
* `TauCeti.SU11.IsPrincipalSeriesRealization.eq_principalSeries`: the realization is unique.
* `TauCeti.SU11.principalSeries_ae_eq`, `TauCeti.SU11.continuous_principalSeries_apply`:
  `principalSeries τ e` realizes the formula and has continuous orbit maps.
* `TauCeti.SU11.principalSeries_eq_multiplierRep`: `principalSeries τ e` is the multiplier
  representation `TauCeti.multiplierRep` of the principal-series multiplier.
* `TauCeti.SU11.principalSeries_toLp`: on continuous functions, `principalSeries τ e` is the
  multiplier representation on `C(𝕋, ℂ)`.
* `TauCeti.SU11.isUnitary_principalSeries_iff`: `principalSeries τ e` is unitary exactly when
  `Re τ = -1/2`.
* `TauCeti.SU11.inner_principalSeries`: the Hermitian adjoint of `T_{(τ, e/2)}(g)` is
  `T_{(-conj τ - 1, e/2)}(g⁻¹)`.
* `TauCeti.SU11.principalSeries_rotation`: the character `e^{inθ}` has weight `n - e/2` under the
  rotations `k_α`, that is `T(k_α) e^{inθ} = e^{i(n - e/2)α} e^{inθ}`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.1 (1)–(5), pp. 298–299, §6.4.5 (1)–(3), pp. 306–307 (Hermitian
  adjoint), and §6.4.6 (1)–(4), pp. 307–308 (unitarity).
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2,
  Examples 2–3, pp. 109–111.

The definitions and the plan of the proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/CircleModel.lean`.
-/

public noncomputable section

open AddCircle Complex MeasureTheory
open scoped ComplexConjugate Real ENNReal Topology InnerProductSpace

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `θ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- On the line `Re τ = -1/2` the principal-series action has a unitary realization on `L²`. -/
private theorem exists_isUnitary_ae_eq_principalAction {τ : ℂ} (hτ : τ.re = -1 / 2) (e : Fin 2) :
    ∃ U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π))),
      U.IsUnitary ∧ ∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f := by
  simp only [principalAction_eq_multiplierAction]
  refine (exists_isUnitary_multiplierAction_iff (isMultiplierCocycle_principalMultiplier τ e)
    (fun g ↦ (continuous_principalMultiplier τ e g).aemeasurable) (fun g ↦ ?_)
    isQuasiInvariantWith_haarAddCircle).2 fun g ↦ .of_forall fun θ ↦ ?_
  · exact aemeasurable_ofReal_inv_norm_circleDenominator_sq g
  · rw [enorm_principalMultiplier_sq, inv_norm_circleDenominator_sq, hτ]
    norm_num

/-! ### The principal series on `L²` -/

/-- A representation on `L²` of the circle realizes the principal series when it agrees almost
everywhere with the pointwise formula `principalAction` and has continuous orbit maps. -/
def IsPrincipalSeriesRealization (τ : ℂ) (e : Fin 2)
    (U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π)))) : Prop :=
  (∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f) ∧
    ∀ f, Continuous fun g ↦ U g f

/-- A realization of the principal series agrees almost everywhere with the pointwise formula and
has continuous orbit maps. -/
theorem isPrincipalSeriesRealization_iff {τ : ℂ} {e : Fin 2}
    {U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π)))} :
    IsPrincipalSeriesRealization τ e U ↔
      (∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f) ∧
        ∀ f, Continuous fun g ↦ U g f :=
  Iff.rfl

/-- The principal-series formula is realized by a representation on `L²` whose operators are
bounded by a continuous function of `g`. -/
private theorem exists_ae_eq_principalAction_and_norm_le (τ : ℂ) (e : Fin 2) :
    ∃ (U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π)))) (C : SU11 → ℝ),
      Continuous C ∧ (∀ g, 0 ≤ C g) ∧
      (∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f) ∧
        ∀ g f, ‖U g f‖ ≤ C g * ‖f‖ := by
  have hq (g : SU11) := isQuasiInvariantWith_haarAddCircle.quasiMeasurePreserving_smul g
  obtain ⟨U₀, hU₀u, hU₀⟩ :=
    exists_isUnitary_ae_eq_principalAction (τ := -1 / 2) (by norm_num) e
  obtain ⟨C, hC, hCle⟩ := exists_continuous_norm_circleDenominator_rpow_le (2 * τ.re + 1)
  -- The action with parameter `τ` is dominated by `C g` times the unitary one.
  have hle (g : SU11) (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) : ∀ᵐ θ ∂haarAddCircle,
      ‖multiplierAction (principalMultiplier τ e) g f θ‖ ≤ C g * ‖U₀ g f θ‖ := by
    filter_upwards [hU₀ g f] with θ hθ
    rw [← principalAction_eq_multiplierAction, norm_principalAction, hθ]
    exact mul_le_mul_of_nonneg_right (hCle g θ) (norm_nonneg _)
  have hMem (g : SU11) (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
      MemLp (multiplierAction (principalMultiplier τ e) g f) 2 haarAddCircle :=
    (Lp.memLp (U₀ g f)).of_le_mul (aestronglyMeasurable_multiplierAction
      (continuous_principalMultiplier τ e g).aemeasurable (hq g⁻¹)
      (Lp.aestronglyMeasurable f)) (hle g f)
  obtain ⟨U, hU⟩ := exists_multiplierRepresentation
    (isMultiplierCocycle_principalMultiplier τ e) (fun g ↦ (hq g).tendsto_ae) hMem
  refine ⟨U, C, hC, fun g ↦ (Real.rpow_nonneg (norm_nonneg _) _).trans (hCle g 0),
    fun g f ↦ by rw [principalAction_eq_multiplierAction]; exact hU g f, fun g f ↦ ?_⟩
  rw [← hU₀u.norm_map g f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hU g f, hle g f] with θ hθ hθ'
  rwa [hθ]

/-- **Principal series on `L²`.** For every `τ` and `e` the principal-series formula is realized
by a representation on `L²` of the circle with continuous orbit maps. -/
theorem exists_principalSeries (τ : ℂ) (e : Fin 2) :
    ∃ U, IsPrincipalSeriesRealization τ e U := by
  obtain ⟨U, C, hC, hC0, hU, hOp⟩ := exists_ae_eq_principalAction_and_norm_le τ e
  refine ⟨U, hU, fun f ↦ ?_⟩
  -- On continuous functions the orbit maps are the images of those on `C(𝕋, ℂ)`.
  have hα := isMultiplierCocycle_principalMultiplier τ e
  have hαc := continuous_principalMultiplier τ e
  have hk (k : C(𝕋, ℂ)) (g : SU11) : U g (ContinuousMap.toLp 2 haarAddCircle ℂ k) =
      ContinuousMap.toLp 2 haarAddCircle ℂ (continuousMultiplierRepresentation hα hαc g k) :=
    apply_toLp_eq_toLp_continuousMultiplierRepresentation hα hαc
      (fun g f ↦ by rw [← principalAction_eq_multiplierAction]; exact hU g f)
      (isQuasiInvariantWith_haarAddCircle.quasiMeasurePreserving_smul g⁻¹).tendsto_ae k
  have horbit (k : C(𝕋, ℂ)) :
      Continuous fun g ↦ U g (ContinuousMap.toLp 2 haarAddCircle ℂ k) := by
    simp only [hk k]
    exact (ContinuousMap.toLp 2 haarAddCircle ℂ).continuous.comp
      (continuous_continuousMultiplierRepresentation_apply hα hαc
        (continuous_uncurry_principalMultiplier τ e) k)
  -- Continuous functions are dense in `L²` and the operators are locally uniformly bounded.
  have hdense : DenseRange (ContinuousMap.toLp 2 haarAddCircle ℂ :
      C(𝕋, ℂ) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := 2 * π))) :=
    ContinuousMap.toLp_denseRange ℂ haarAddCircle ℂ (by simp)
  refine continuous_iff_continuousAt.2 fun g ↦
    continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  have hB : 0 < C g + 1 := add_pos_of_nonneg_of_pos (hC0 g) one_pos
  obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hdense f) (ε / (C g + 1)) (div_pos hε hB)
  refine ⟨{a | C a < C g + 1}, hC.continuousAt.eventually_lt continuousAt_const (lt_add_one _),
    fun a ↦ U a (ContinuousMap.toLp 2 haarAddCircle ℂ k),
    (horbit k).continuousAt, fun a ha ↦ hεu ?_⟩
  rw [dist_eq_norm] at hk ⊢
  calc ‖U a f - U a (ContinuousMap.toLp 2 haarAddCircle ℂ k)‖
      = ‖U a (f - ContinuousMap.toLp 2 haarAddCircle ℂ k)‖ := by rw [map_sub]
    _ ≤ C a * ‖f - ContinuousMap.toLp 2 haarAddCircle ℂ k‖ := hOp a _
    _ ≤ (C g + 1) * ‖f - ContinuousMap.toLp 2 haarAddCircle ℂ k‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt ha) (norm_nonneg _)
    _ < ε := by rwa [lt_div_iff₀' hB] at hk

open scoped Classical in
/-- The principal series `T_{(τ, e/2)}` of `SU(1,1)` on `L²` of the circle: the realization of
the pointwise formula `principalAction`, which exists for every `τ` and `e`
(`TauCeti.SU11.exists_principalSeries`); the definition falls back to the trivial representation
if there were none. -/
def principalSeries (τ : ℂ) (e : Fin 2) :
    ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π))) :=
  if h : ∃ U, IsPrincipalSeriesRealization τ e U then h.choose else .ofMonoidHom 1

/-- The principal series realizes the principal-series formula. -/
theorem isPrincipalSeriesRealization_principalSeries (τ : ℂ) (e : Fin 2) :
    IsPrincipalSeriesRealization τ e (principalSeries τ e) := by
  have h := exists_principalSeries τ e
  simp only [principalSeries, h, ↓reduceDIte]
  exact h.choose_spec

/-- The `L²` action of the principal series agrees almost everywhere with the pointwise
formula. -/
theorem principalSeries_ae_eq (τ : ℂ) (e : Fin 2) (g : SU11)
    (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    (principalSeries τ e g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f :=
  (isPrincipalSeriesRealization_principalSeries τ e).1 g f

/-- Every orbit map of the principal series on `L²` is continuous. -/
theorem continuous_principalSeries_apply (τ : ℂ) (e : Fin 2)
    (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    Continuous fun g ↦ principalSeries τ e g f :=
  (isPrincipalSeriesRealization_principalSeries τ e).2 f

/-- The principal series is the multiplier representation of the principal-series multiplier for
the left action `g • θ = circleAct g⁻¹ θ` on the circle. -/
theorem principalSeries_eq_multiplierRep (τ : ℂ) (e : Fin 2) :
    principalSeries τ e = multiplierRep haarAddCircle (principalMultiplier τ e) :=
  (multiplierRep_eq fun g f ↦ by
    rw [← principalAction_eq_multiplierAction]
    exact principalSeries_ae_eq τ e g f).symm

/-- On the classes of continuous functions the principal series is the multiplier representation
on `C(𝕋, ℂ)`. -/
theorem principalSeries_toLp (τ : ℂ) (e : Fin 2) (g : SU11) (k : C(𝕋, ℂ)) :
    principalSeries τ e g (ContinuousMap.toLp 2 haarAddCircle ℂ k) =
      ContinuousMap.toLp 2 haarAddCircle ℂ
        (continuousMultiplierRepresentation (isMultiplierCocycle_principalMultiplier τ e)
          (continuous_principalMultiplier τ e) g k) :=
  apply_toLp_eq_toLp_continuousMultiplierRepresentation _ _
    (fun g f ↦ by rw [← principalAction_eq_multiplierAction]; exact principalSeries_ae_eq τ e g f)
    (isQuasiInvariantWith_haarAddCircle.quasiMeasurePreserving_smul g⁻¹).tendsto_ae k

/-- **Uniqueness of the realization.** A representation on `L²` that agrees almost everywhere
with the principal-series formula is `principalSeries τ e`. -/
theorem eq_principalSeries_of_ae_eq {τ : ℂ} {e : Fin 2}
    {U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π)))}
    (hU : ∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[haarAddCircle] principalAction τ e g f) :
    U = principalSeries τ e :=
  multiplierRep_unique (α := principalMultiplier τ e)
    (fun g f ↦ by rw [← principalAction_eq_multiplierAction]; exact hU g f)
    (fun g f ↦ by
      rw [← principalAction_eq_multiplierAction]
      exact principalSeries_ae_eq τ e g f)

/-- A realization of the principal series is `principalSeries τ e`. -/
theorem IsPrincipalSeriesRealization.eq_principalSeries {τ : ℂ} {e : Fin 2}
    {U : ContRepresentation ℂ SU11 (Lp ℂ 2 (haarAddCircle (T := 2 * π)))}
    (hU : IsPrincipalSeriesRealization τ e U) : U = principalSeries τ e :=
  eq_principalSeries_of_ae_eq hU.1

/-- **Unitarity of the principal series.** `T_{(τ, e/2)}` is unitary on `L²` of the circle
exactly on the line `Re τ = -1/2`. -/
theorem isUnitary_principalSeries_iff (τ : ℂ) (e : Fin 2) :
    (principalSeries τ e).IsUnitary ↔ τ.re = -1 / 2 := by
  constructor
  · intro h
    -- The unitarity criterion `|α|² = ρ` holds almost everywhere, hence everywhere by continuity.
    have hcrit := (exists_isUnitary_multiplierAction_iff
      (isMultiplierCocycle_principalMultiplier τ e)
      (fun g ↦ (continuous_principalMultiplier τ e g).aemeasurable) (fun g ↦ ?_)
      isQuasiInvariantWith_haarAddCircle).1 ⟨principalSeries τ e, h, fun g f ↦ by
        rw [← principalAction_eq_multiplierAction]
        exact principalSeries_ae_eq τ e g f⟩ (boost 2)
    · have hu := continuous_norm_circleDenominator (boost 2)
      have hpos (θ : 𝕋) : 0 < ‖circleDenominator (boost 2) (AddCircle.fourier 1 θ)‖ :=
        norm_pos_iff.2 (circleDenominator_fourier_ne_zero _ θ)
      simp only [enorm_principalMultiplier_sq, inv_norm_circleDenominator_sq] at hcrit
      have heq := ((ENNReal.continuous_ofReal.comp
        (hu.rpow_const fun θ ↦ .inl (hpos θ).ne')).ae_eq_iff_eq haarAddCircle
        (ENNReal.continuous_ofReal.comp (hu.rpow_const fun θ ↦ .inl (hpos θ).ne'))).1 hcrit
      have h0 := congrFun heq 0
      have hden : ‖circleDenominator (boost 2) (AddCircle.fourier 1 (0 : 𝕋))‖ = Real.exp 1 := by
        rw [circleDenominator_def, AddCircle.fourier_eval_zero, mul_one, entryB_boost, entryA_boost,
          Complex.conj_ofReal, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
        norm_num [Real.sinh_add_cosh]
      simp only [Function.comp_apply, hden] at h0
      rw [ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (Real.exp_pos 1).le _)
        (Real.rpow_nonneg (Real.exp_pos 1).le _), Real.exp_one_rpow, Real.exp_one_rpow,
        Real.exp_eq_exp] at h0
      linarith
    · exact aemeasurable_ofReal_inv_norm_circleDenominator_sq g
  · intro hτ
    obtain ⟨U, hUu, hU⟩ := exists_isUnitary_ae_eq_principalAction hτ e
    exact eq_principalSeries_of_ae_eq hU ▸ hUu

/-! ### The Hermitian adjoint -/

/-- **Hermitian adjoint.** The adjoint of `T_{(τ, e/2)}(g)` on `L²` of the circle is
`T_{(-conj τ - 1, e/2)}(g⁻¹)`. -/
theorem inner_principalSeries (τ : ℂ) (e : Fin 2) (g : SU11)
    (f h : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    ⟪principalSeries τ e g f, h⟫_ℂ = ⟪f, principalSeries (-conj τ - 1) e g⁻¹ h⟫_ℂ := by
  let K : 𝕋 → ℂ := fun θ ↦ ⟪principalMultiplier τ e g (g • θ) * f θ, h (g • θ)⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  calc ∫ θ, ⟪principalSeries τ e g f θ, h θ⟫_ℂ ∂haarAddCircle
      = ∫ θ, K (g⁻¹ • θ) ∂haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [principalSeries_ae_eq τ e g f] with θ hθ
        simp only [K, smul_inv_smul]
        rw [hθ, principalAction_def, circleMulAction_smul, inv_inv]
    _ = ∫ θ, (‖circleDenominator g⁻¹ (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ • K θ ∂haarAddCircle := by
        simpa only [ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _))] using
          isQuasiInvariantWith_haarAddCircle.integral_comp_smul
            (aemeasurable_ofReal_inv_norm_circleDenominator_sq g⁻¹)
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) K
    _ = ∫ θ, ⟪f θ, principalAction (-conj τ - 1) e g⁻¹ h θ⟫_ℂ ∂haarAddCircle := by
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        simp only [K, circleMulAction_smul g, principalMultiplier_circleAct_inv,
          principalAction_def, RCLike.inner_apply', map_mul, Complex.real_smul,
          ← principalMultiplier_adjoint τ e g⁻¹ θ]
        ring
    _ = ∫ θ, ⟪f θ, principalSeries (-conj τ - 1) e g⁻¹ h θ⟫_ℂ ∂haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [principalSeries_ae_eq (-conj τ - 1) e g⁻¹ h] with θ hθ
        rw [hθ]

/-! ### Weights -/

/-- **Weights.** The character `e_m = e^{inθ}`, `m = n - e/2`, is an eigenvector of the rotation
`k_α` in the principal series: `T(k_α) e_m = e^{imα} e_m`. -/
theorem principalSeries_rotation (τ : ℂ) (e : Fin 2) (n : ℤ) (α : ℝ) :
    principalSeries τ e (rotation α) (AddCircle.fourierLp (T := 2 * π) 2 n) =
      Complex.exp (((n : ℂ) - (e : ℂ) / 2) * α * Complex.I) •
        AddCircle.fourierLp (T := 2 * π) 2 n := by
  refine Lp.ext ?_
  have hm : MeasurePreserving (fun θ : 𝕋 ↦ (α : 𝕋) + θ) haarAddCircle haarAddCircle :=
    measurePreserving_add_left haarAddCircle _
  have hfourier := AddCircle.coeFn_fourierLp (T := 2 * π) 2 n
  filter_upwards [
    principalSeries_ae_eq τ e (rotation α) (AddCircle.fourierLp (T := 2 * π) 2 n),
    Lp.coeFn_smul (Complex.exp (((n : ℂ) - (e : ℂ) / 2) * α * Complex.I))
      (AddCircle.fourierLp (T := 2 * π) 2 n), hfourier,
    hm.quasiMeasurePreserving.ae_eq_comp hfourier]
    with θ hleft hright hθ htrans
  have hadd : AddCircle.fourier n ((α : 𝕋) + θ) =
      Complex.exp ((n : ℂ) * α * Complex.I) * AddCircle.fourier n θ := by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
      ← AddCircle.fourier_apply, ← AddCircle.fourier_apply, AddCircle.fourier_coe_apply]
    congr 2
    push_cast
    field_simp
  simp only [Function.comp_apply] at htrans
  rw [hleft, hright, principalAction_def, circleAct_rotation, principalMultiplier_rotation,
    Pi.smul_apply, smul_eq_mul, hθ, htrans, hadd, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end TauCeti.SU11
