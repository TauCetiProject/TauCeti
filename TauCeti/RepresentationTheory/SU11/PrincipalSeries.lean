/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Multiplier.Rep
public import TauCeti.RepresentationTheory.SU11.CircleModel
public import TauCeti.RepresentationTheory.SU11.Euler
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

* `TauCeti.SU11.isQuasiInvariantWith_haarAddCircle`: the Haar probability measure of the circle
  is quasi-invariant with density `|b e^{iθ} + conj a|⁻²`.
* `TauCeti.SU11.norm_principalMultiplier`: `|α(g, θ)| = |u|^{2 Re τ}`.
* `TauCeti.SU11.exists_principalSeries`: for every `τ` and `e` a realization exists.
* `TauCeti.SU11.IsPrincipalSeriesRealization.eq_principalSeries`: the realization is unique.
* `TauCeti.SU11.principalSeries_ae_eq`, `TauCeti.SU11.continuous_principalSeries_apply`:
  `principalSeries τ e` realizes the formula and has continuous orbit maps.
* `TauCeti.SU11.principalSeries_eq_multiplierRep`: `principalSeries τ e` is the multiplier
  representation `TauCeti.multiplierRep` of the principal-series multiplier.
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

/-! ### Quasi-invariance of the Haar measure of the circle -/

/-- **Quasi-invariance.** Under the left action `g • θ = circleAct g⁻¹ θ` the Haar probability
measure of the circle is quasi-invariant, with density `|b e^{iθ} + conj a|⁻²`, where `(a, b)` is
the top row of `g`. -/
theorem isQuasiInvariantWith_haarAddCircle :
    (haarAddCircle (T := 2 * π)).IsQuasiInvariantWith fun (g : SU11) (θ : 𝕋) ↦
      ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ := by
  refine Measure.isQuasiInvariantWith_iff.2 fun g ↦ ?_
  have hden (z : ℂ) : entryA g⁻¹ - entryB g⁻¹ * z = circleDenominator g z := by
    rw [entryA_inv, entryB_inv, circleDenominator_def, neg_mul, sub_neg_eq_add, add_comm,
      starRingEnd_apply]
  rw [funext (circleMulAction_smul g), map_circleAct_haar]
  simp only [hden]

/-! ### The modulus of the multiplier -/

/-- The modulus of the principal-series multiplier is `|u|^{2 Re τ}`,
`u = b e^{iθ} + conj a`. -/
theorem norm_principalMultiplier (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    ‖principalMultiplier τ e g θ‖ = ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (2 * τ.re) := by
  have hn : 0 < ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
    norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  simp only [principalMultiplier_def, norm_mul, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hn.le, div_self hn.ne', one_pow, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hn, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]

/-- The squared modulus of the principal-series multiplier, as an extended nonnegative real. -/
private theorem enorm_principalMultiplier_sq (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    ‖principalMultiplier τ e g θ‖ₑ ^ 2 =
      ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (4 * τ.re)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_principalMultiplier,
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  congr 2
  push_cast
  ring

/-- The density of the Haar measure as a real power of the modulus of the denominator. -/
private theorem inv_norm_circleDenominator_sq (g : SU11) (θ : 𝕋) :
    (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ =
      ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (-2 : ℝ) := by
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]

/-- The modulus `|b e^{iθ} + conj a|` is a continuous function of `θ`. -/
private theorem continuous_norm_circleDenominator (g : SU11) :
    Continuous fun θ : 𝕋 ↦ ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
  (continuous_circleDenominator_fourier.comp (Continuous.prodMk_right g)).norm

/-- The density of the Haar measure under the action is measurable. -/
private theorem aemeasurable_ofReal_inv_norm_circleDenominator_sq (g : SU11) :
    AEMeasurable (fun θ : 𝕋 ↦ ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹)
      (haarAddCircle (T := 2 * π)) :=
  ((continuous_norm_circleDenominator g).measurable.pow_const 2).inv.ennreal_ofReal.aemeasurable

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

/-- For general `τ`, the modulus of the principal-series action is that of the action with
parameter `-1/2` times `|u|^{2 Re τ + 1}`. -/
private theorem norm_principalAction (τ : ℂ) (e : Fin 2) (g : SU11) (f : 𝕋 → ℂ) (θ : 𝕋) :
    ‖principalAction τ e g f θ‖ = ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (2 * τ.re + 1) *
      ‖principalAction (-1 / 2) e g f θ‖ := by
  have hn : 0 < ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
    norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  have hre : (2 : ℝ) * (-1 / 2 : ℂ).re = -1 := by norm_num
  rw [principalAction_def, principalAction_def, norm_mul, norm_mul, norm_principalMultiplier,
    norm_principalMultiplier, hre, ← mul_assoc, ← Real.rpow_add hn, add_neg_cancel_right]

/-- The factor `|u|^s` is bounded on the circle by a continuous function of `g`. -/
private theorem exists_continuous_norm_circleDenominator_rpow_le (s : ℝ) :
    ∃ C : SU11 → ℝ, Continuous C ∧
      ∀ g (θ : 𝕋), ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ s ≤ C g := by
  let W : C(SU11 × 𝕋, ℝ) := ⟨fun p ↦ ‖circleDenominator p.1 (AddCircle.fourier 1 p.2)‖ ^ s,
    continuous_circleDenominator_fourier.norm.rpow_const fun p ↦
      .inl (norm_ne_zero_iff.2 (circleDenominator_fourier_ne_zero p.1 p.2))⟩
  exact ⟨fun g ↦ ‖W.curry g‖, W.curry.continuous.norm,
    fun g θ ↦ (le_abs_self _).trans ((W.curry g).norm_coe_le_norm θ)⟩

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
      ContinuousMap.toLp 2 haarAddCircle ℂ (continuousMultiplierRepresentation hα hαc g k) := by
    refine Lp.ext ?_
    filter_upwards [hU g (ContinuousMap.toLp 2 haarAddCircle ℂ k),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle
        (continuousMultiplierRepresentation hα hαc g k),
      (isQuasiInvariantWith_haarAddCircle.quasiMeasurePreserving_smul g⁻¹).ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle k)] with θ h₁ h₂ h₃
    rw [h₁, h₂, continuousMultiplierRepresentation_apply, principalAction_eq_multiplierAction,
      multiplierAction_apply, multiplierAction_apply]
    exact congrArg (principalMultiplier τ e g θ * ·) h₃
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

/-- **Change of variables on the circle.** Translating the argument by `g` multiplies the Haar
integral by the density `|b e^{iθ} + conj a|⁻²`. -/
private theorem integral_comp_smul (g : SU11) (K : 𝕋 → ℂ) :
    ∫ θ, K (g • θ) ∂(haarAddCircle (T := 2 * π)) =
      ∫ θ, (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ • K θ ∂haarAddCircle := by
  have hmap := (MeasurableEquiv.smul g).measurableEmbedding.integral_map
    (μ := haarAddCircle (T := 2 * π)) K
  simp only [MeasurableEquiv.smul_apply] at hmap
  rw [← hmap, isQuasiInvariantWith_haarAddCircle.map_smul g,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_ofReal_inv_norm_circleDenominator_sq g)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _))]

/-- Along the inverse map, the multiplier is the reciprocal of the multiplier of the inverse. -/
private theorem principalMultiplier_circleAct_inv (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    principalMultiplier τ e g (circleAct g⁻¹ θ) = (principalMultiplier τ e g⁻¹ θ)⁻¹ := by
  have h := principalMultiplier_mul τ e g⁻¹ g θ
  rw [inv_mul_cancel, principalMultiplier_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The density times the conjugate reciprocal multiplier is the multiplier with parameter
`-conj τ - 1`. -/
private theorem principalMultiplier_adjoint (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    (((‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        conj (principalMultiplier τ e g θ)⁻¹ = principalMultiplier (-conj τ - 1) e g θ := by
  set u := circleDenominator g (AddCircle.fourier 1 θ)
  have hn : 0 < ‖u‖ := norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  have hr : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have harg : Complex.arg (‖u‖ : ℂ) ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hn.le]
    exact Real.pi_ne_zero.symm
  have hconj : conj ((‖u‖ : ℂ) ^ (2 * τ)) = (‖u‖ : ℂ) ^ (2 * conj τ) := by
    have h := (Complex.cpow_conj (‖u‖ : ℂ) (2 * τ) harg).symm
    rwa [Complex.conj_ofReal, map_mul, map_ofNat] at h
  have hphase : u / (‖u‖ : ℂ) * conj (u / (‖u‖ : ℂ)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hn.le, div_self hn.ne', one_pow, Complex.ofReal_one]
  have hexp : 2 * (-conj τ - 1) + 2 * conj τ = -((2 : ℕ) : ℂ) := by
    push_cast
    ring
  have hprod : principalMultiplier (-conj τ - 1) e g θ * conj (principalMultiplier τ e g θ) =
      (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    calc principalMultiplier (-conj τ - 1) e g θ * conj (principalMultiplier τ e g θ)
        = (‖u‖ : ℂ) ^ (2 * (-conj τ - 1)) * (u / (‖u‖ : ℂ)) ^ (e : ℕ) *
            ((‖u‖ : ℂ) ^ (2 * conj τ) * conj (u / (‖u‖ : ℂ)) ^ (e : ℕ)) := by
          rw [principalMultiplier_def, principalMultiplier_def, map_mul, map_pow, hconj]
      _ = (‖u‖ : ℂ) ^ (2 * (-conj τ - 1) + 2 * conj τ) *
            (u / (‖u‖ : ℂ) * conj (u / (‖u‖ : ℂ))) ^ (e : ℕ) := by
          rw [Complex.cpow_add _ _ hr, mul_pow]
          ring
      _ = (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, hphase, one_pow, mul_one,
            Complex.ofReal_inv, Complex.ofReal_pow]
  have hm : principalMultiplier τ e g θ ≠ 0 := norm_ne_zero_iff.1 <| by
    rw [norm_principalMultiplier]
    exact (Real.rpow_pos_of_pos hn _).ne'
  rw [← hprod, mul_assoc, ← map_mul, mul_inv_cancel₀ hm, map_one, mul_one]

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
    _ = ∫ θ, (‖circleDenominator g⁻¹ (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ • K θ ∂haarAddCircle :=
        integral_comp_smul g⁻¹ K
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

/-- The rotation `k_α` translates the angle by `α`. -/
theorem circleAct_rotation (α : ℝ) (θ : 𝕋) : circleAct (rotation α) θ = (α : 𝕋) + θ := by
  refine injective_toCircle Real.two_pi_pos.ne' (Subtype.ext ?_)
  rw [coe_toCircle_circleAct, diskAct_def, circleDenominator_def, entryA_rotation,
    entryB_rotation, map_zero, add_zero, zero_mul, zero_add, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, div_inv_eq_mul, toCircle_add, Circle.coe_mul, toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, mul_right_comm, ← Circle.coe_mul, ← Circle.exp_add,
    add_halves]

/-- On a rotation `k_α` the principal-series multiplier is the constant `e^{-i e α / 2}`. -/
theorem principalMultiplier_rotation (τ : ℂ) (e : Fin 2) (α : ℝ) (θ : 𝕋) :
    principalMultiplier τ e (rotation α) θ = Complex.exp (-((e : ℂ) * α / 2) * Complex.I) := by
  have hu : circleDenominator (rotation α) (AddCircle.fourier 1 θ) =
      Complex.exp (-(α / 2 : ℝ) * Complex.I) := by
    rw [circleDenominator_def, entryA_rotation, entryB_rotation, zero_mul, zero_add,
      Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_mul]
  have hnorm : ‖Complex.exp (-(α / 2 : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [principalMultiplier_def]
  simp only [hu, hnorm, Complex.ofReal_one, Complex.one_cpow, one_mul, div_one,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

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
