/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc
public import TauCeti.RepresentationTheory.SU11.CircleModel
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# The holomorphic discrete series of `SU(1,1)` in the Bergman model

An element `g` of `SU(1,1)` with top row `(a, b)` acts on the unit disc on the right by
`z · g = (a z + conj b) / (b z + conj a)`. The holomorphic discrete series of weight `k` acts on
functions on the disc by `(T(g) h)(z) = (b z + conj a) ^ (-k) h(z · g)`, and the antiholomorphic one
with the conjugate factor. Both preserve the square norm for the weighted Bergman measure
`TauCeti.bergmanMeasure k`, and the holomorphic one preserves holomorphy, the other antiholomorphy.
The transformation law of the measure and the mean value property give the Bergman kernel
`(1 - z conj w) ^ (-k)` of the disc.

## Main definitions

* `TauCeti.SU11.discreteAction`: the action `h ↦ (b z + conj a) ^ (-k) h(z · g)`.
* `TauCeti.SU11.antiDiscreteAction`: the action `h ↦ conj ((b z + conj a) ^ (-k)) h(z · g)`.

## Main results

* `TauCeti.SU11.measurePreserving_diskAct`: the weighted Bergman measure with the density
  `|b z + conj a| ^ (-2 k)` is carried to the weighted Bergman measure by `z ↦ z · g`.
* `TauCeti.SU11.discreteAction_isometry`: the disc is preserved, and the holomorphic action is
  multiplicative on it and preserves holomorphy and the square norm.
* `TauCeti.SU11.antiDiscreteAction_spec`: the same for the antiholomorphic action.
* `TauCeti.SU11.discreteAction_rotation`: the monomials `z ^ j` have weight `k / 2 + j`, the
  monomials `conj z ^ j` have weight `-(k / 2 + j)`.
* `TauCeti.integral_kernel_mul_bergmanMeasure`: the reproducing property
  `∫ (1 - w conj z) ^ (-k) h(z) dμ(z) = h(w)` for `k ≥ 2` and integrable holomorphic `h`.
* `TauCeti.kernel_weightedBergmanSpace_unitBall`: the reproducing kernel of the weighted Bergman
  space of the disc is `(1 - z conj w) ^ (-k)`.

## References

* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18,
  (5.171)–(5.176), pp. 234–236.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.6, pp. 309–310.
-/

public noncomputable section

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace TauCeti

namespace SU11

/-! ### The two actions -/

/-- The holomorphic discrete series action of weight `k` on functions:
`(b z + conj a) ^ (-k) h(z · g)`, where `z · g = (a z + conj b) / (b z + conj a)`. -/
def discreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  circleDenominator g z ^ (-(k : ℤ)) * h (diskAct g z)

/-- The value of the holomorphic discrete series action. -/
theorem discreteAction_def (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) :
    discreteAction k g h z = circleDenominator g z ^ (-(k : ℤ)) * h (diskAct g z) :=
  (rfl)

/-- The antiholomorphic discrete series action of weight `k` on functions:
`conj ((b z + conj a) ^ (-k)) h(z · g)`, where `z · g = (a z + conj b) / (b z + conj a)`. -/
def antiDiscreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (circleDenominator g z ^ (-(k : ℤ))) * h (diskAct g z)

/-- The value of the antiholomorphic discrete series action. -/
theorem antiDiscreteAction_def (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) :
    antiDiscreteAction k g h z = conj (circleDenominator g z ^ (-(k : ℤ))) * h (diskAct g z) :=
  (rfl)

/-- The antiholomorphic action is the holomorphic one conjugated by complex conjugation of the
values. -/
theorem conj_discreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) :
    conj (discreteAction k g h z) = antiDiscreteAction k g (fun w ↦ conj (h w)) z := by
  rw [discreteAction_def, antiDiscreteAction_def, map_mul]

/-- The holomorphic action is the antiholomorphic one conjugated by complex conjugation of the
values. -/
theorem conj_antiDiscreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) (z : ℂ) :
    conj (antiDiscreteAction k g h z) = discreteAction k g (fun w ↦ conj (h w)) z := by
  rw [discreteAction_def, antiDiscreteAction_def, map_mul, conj_conj]

/-- The identity acts trivially in the holomorphic discrete series. -/
@[simp]
theorem discreteAction_one (k : ℕ) (h : ℂ → ℂ) : discreteAction k 1 h = h := by
  ext z
  simp [discreteAction_def]

/-- The identity acts trivially in the antiholomorphic discrete series. -/
@[simp]
theorem antiDiscreteAction_one (k : ℕ) (h : ℂ → ℂ) : antiDiscreteAction k 1 h = h := by
  ext z
  simp [antiDiscreteAction_def]

/-- The holomorphic action is multiplicative at every point where the denominator of the first
factor does not vanish, in particular on the closed unit disc. -/
theorem discreteAction_mul (k : ℕ) (g g' : SU11) (h : ℂ → ℂ) {z : ℂ}
    (hz : circleDenominator g z ≠ 0) :
    discreteAction k (g * g') h z = discreteAction k g (discreteAction k g' h) z := by
  simp only [discreteAction_def]
  rw [circleDenominator_mul g g' hz, diskAct_mul g g' hz, mul_zpow, mul_assoc]

/-- The antiholomorphic action is multiplicative at every point where the denominator of the first
factor does not vanish, in particular on the closed unit disc. -/
theorem antiDiscreteAction_mul (k : ℕ) (g g' : SU11) (h : ℂ → ℂ) {z : ℂ}
    (hz : circleDenominator g z ≠ 0) :
    antiDiscreteAction k (g * g') h z = antiDiscreteAction k g (antiDiscreteAction k g' h) z := by
  apply (starRingEnd ℂ).injective
  simp only [conj_antiDiscreteAction, discreteAction_mul k g g' _ hz]

/-- The holomorphic action preserves holomorphy on the unit disc. -/
theorem differentiableOn_discreteAction (k : ℕ) (g : SU11) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) :
    DifferentiableOn ℂ (discreteAction k g h) (ball 0 1) := by
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : circleDenominator g z ≠ 0 :=
    circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le
  have hden : DifferentiableOn ℂ (circleDenominator g) (ball 0 1) := fun z _ ↦
    (hasDerivAt_circleDenominator g z).differentiableAt.differentiableWithinAt
  have hact : DifferentiableOn ℂ (diskAct g) (ball 0 1) := fun z hz ↦
    (hasDerivAt_diskAct g (hne z hz)).differentiableAt.differentiableWithinAt
  rw [funext (discreteAction_def k g h)]
  exact (hden.zpow (Or.inl hne)).mul (hh.comp hact (bijOn_diskAct_ball g).mapsTo)

/-! ### The transformation law of the weighted Bergman measure -/

/-- **Change of variables.** The lower integral of any function against the weighted Bergman measure
is unchanged under the substitution `z ↦ z · g` with the factor `|b z + conj a| ^ (-2 k)`. -/
theorem lintegral_comp_diskAct (k : ℕ) (g : SU11) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, ‖(circleDenominator g z)⁻¹‖ₑ ^ (2 * k) * f (diskAct g z) ∂bergmanMeasure k =
      ∫⁻ z, f z ∂bergmanMeasure k := by
  rcases lt_or_ge k 2 with hk | hk
  · simp [bergmanMeasure_eq_zero hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : circleDenominator g z ≠ 0 :=
    circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le
  rw [lintegral_bergmanMeasure, lintegral_bergmanMeasure]
  conv_rhs => rw [← (bijOn_diskAct_ball g).image_eq]
  rw [lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ (hasDerivAt_diskAct g (hne z hz)).differentiableAt) measurableSet_ball
    (bijOn_diskAct_ball g).injOn]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hd : ‖circleDenominator g z‖ ≠ 0 := norm_ne_zero_iff.2 (hne z hz)
  rw [(hasDerivAt_diskAct g (hne z hz)).deriv, ← mul_assoc, ← mul_assoc, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity),
    one_sub_norm_diskAct_sq g (hne z hz)]
  congr 2
  simp only [norm_inv, norm_pow, inv_pow, Nat.add_sub_cancel, div_pow]
  field_simp
  ring

/-- **Transformation law of the weighted Bergman measure.** The map `z ↦ z · g` carries the
measure with density `|b z + conj a| ^ (-2 k)` for the weighted Bergman measure to the weighted
Bergman measure. -/
theorem measurePreserving_diskAct (k : ℕ) (g : SU11) :
    MeasurePreserving (diskAct g)
      ((bergmanMeasure k).withDensity fun z ↦ ‖(circleDenominator g z)⁻¹‖ₑ ^ (2 * k))
      (bergmanMeasure k) := by
  refine ⟨measurable_diskAct g, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hd : Measurable fun z ↦ ‖(circleDenominator g z)⁻¹‖ₑ ^ (2 * k) := by fun_prop
  rw [lintegral_map hf (measurable_diskAct g),
    lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable (by fun_prop)]
  exact lintegral_comp_diskAct k g f

/-- The holomorphic action preserves the square norm of every function for the weighted Bergman
measure, also when it is infinite. -/
theorem lintegral_enorm_discreteAction_sq (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    ∫⁻ z, ‖discreteAction k g h z‖ₑ ^ 2 ∂bergmanMeasure k =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂bergmanMeasure k := by
  rw [← lintegral_comp_diskAct k g fun z ↦ ‖h z‖ₑ ^ 2]
  refine lintegral_congr fun z ↦ ?_
  rw [discreteAction_def, eNorm_mul, mul_pow, zpow_neg, zpow_natCast, ← inv_pow, eNorm_pow,
    ← pow_mul']

/-- The antiholomorphic action preserves the square norm of every function for the weighted Bergman
measure, also when it is infinite. -/
theorem lintegral_enorm_antiDiscreteAction_sq (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    ∫⁻ z, ‖antiDiscreteAction k g h z‖ₑ ^ 2 ∂bergmanMeasure k =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂bergmanMeasure k := by
  simpa only [← conj_antiDiscreteAction, RCLike.eNorm_conj] using
    lintegral_enorm_discreteAction_sq k g fun z ↦ conj (h z)

/-! ### The discrete series -/

/-- **Holomorphic discrete series.** The map `z ↦ z · g` sends the unit disc to itself, the
holomorphic action of weight `k` is multiplicative on functions on the disc, and it preserves
holomorphy and the square norm for the weighted Bergman measure (which is zero for `k < 2`). -/
theorem discreteAction_isometry (k : ℕ) (g g' : SU11) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) :
    MapsTo (diskAct g) (ball 0 1) (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      discreteAction k (g * g') h z = discreteAction k g (discreteAction k g' h) z) ∧
    DifferentiableOn ℂ (discreteAction k g h) (ball 0 1) ∧
    ∫⁻ z, ‖discreteAction k g h z‖ₑ ^ 2 ∂bergmanMeasure k =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂bergmanMeasure k :=
  ⟨(bijOn_diskAct_ball g).mapsTo, fun _ hz ↦ discreteAction_mul k g g' h
    (circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le),
    differentiableOn_discreteAction k g hh, lintegral_enorm_discreteAction_sq k g h⟩

/-- **Antiholomorphic discrete series.** The antiholomorphic action of weight `k` is multiplicative
on functions on the unit disc, and it preserves antiholomorphy and the square norm for the weighted
Bergman measure (which is zero for `k < 2`). -/
theorem antiDiscreteAction_spec (k : ℕ) (g g' : SU11) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ (fun z ↦ conj (h z)) (ball 0 1)) :
    (∀ z ∈ ball (0 : ℂ) 1,
      antiDiscreteAction k (g * g') h z = antiDiscreteAction k g (antiDiscreteAction k g' h) z) ∧
    DifferentiableOn ℂ (fun z ↦ conj (antiDiscreteAction k g h z)) (ball 0 1) ∧
    ∫⁻ z, ‖antiDiscreteAction k g h z‖ₑ ^ 2 ∂bergmanMeasure k =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂bergmanMeasure k :=
  ⟨fun _ hz ↦ antiDiscreteAction_mul k g g' h
    (circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le),
    by simpa only [conj_antiDiscreteAction] using differentiableOn_discreteAction k g hh,
    lintegral_enorm_antiDiscreteAction_sq k g h⟩

/-- **Weights of the discrete series.** The rotation `k_α` acts on `z ^ j` by `e ^ {i (k/2 + j) α}`
in the holomorphic model and on `conj z ^ j` by `e ^ {-i (k/2 + j) α}` in the antiholomorphic
one. -/
theorem discreteAction_rotation (k j : ℕ) (α : ℝ) :
    discreteAction k (rotation α) (fun z ↦ z ^ j) =
      (fun z ↦ Complex.exp (((k : ℂ) / 2 + j) * α * I) * z ^ j) ∧
    antiDiscreteAction k (rotation α) (fun z ↦ conj z ^ j) =
      (fun z ↦ Complex.exp (-(((k : ℂ) / 2 + j) * α * I)) * conj z ^ j) := by
  have key (z : ℂ) : discreteAction k (rotation α) (fun z ↦ z ^ j) z =
      Complex.exp (((k : ℂ) / 2 + j) * α * I) * z ^ j := by
    have hconj : conj (Complex.exp (((α / 2 : ℝ) : ℂ) * I)) = Complex.exp (-((α / 2 : ℝ) * I)) := by
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofNat]
    rw [discreteAction_def, diskAct_def, circleDenominator_def, entryA_rotation, entryB_rotation,
      Circle.coe_exp, hconj, zero_mul, zero_add, map_zero, add_zero, ← Complex.exp_intCast_mul,
      mul_div_right_comm, ← Complex.exp_sub, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨funext key, funext fun z ↦ ?_⟩
  have h := congrArg conj (key z)
  rw [conj_discreteAction, map_mul, ← Complex.exp_conj] at h
  simpa [Complex.conj_ofNat] using h

end SU11

/-! ### The Bergman kernel of the unit disc -/

/-- The Bergman kernel with one variable in the disc is essentially bounded on the disc. -/
private theorem memLp_top_kernel (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    MemLp (fun z : ℂ ↦ (1 - w * conj z) ^ (-(k : ℤ))) ∞ (bergmanMeasure k) := by
  refine memLp_top_of_bound (Measurable.aestronglyMeasurable (by fun_prop)) ((1 - ‖w‖)⁻¹ ^ k) ?_
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  rw [zpow_neg, zpow_natCast, ← inv_pow, norm_pow, norm_inv]
  have hle : 1 - ‖w‖ ≤ ‖1 - w * conj z‖ := by
    have h1 := norm_sub_norm_le 1 (w * conj z)
    have h2 : ‖w * conj z‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.1 hz).le
    rw [norm_one] at h1
    linarith
  have := sub_pos.2 hw
  gcongr

/-- The Bergman kernel with centre `diskAct g 0` at the moved point `diskAct g z`, in terms of the
denominators. -/
private theorem one_sub_diskAct_zero_mul_conj_diskAct (g : SU11) {z : ℂ}
    (hz : g.circleDenominator z ≠ 0) :
    conj (g.entryA) * (1 - g.diskAct 0 * conj (g.diskAct z)) =
      (conj (g.circleDenominator z))⁻¹ := by
  have ha : conj g.entryA ≠ 0 := (map_ne_zero _).2 (norm_ne_zero_iff.1 g.norm_entryA_pos.ne')
  have hz' : conj (g.circleDenominator z) ≠ 0 := (map_ne_zero _).2 hz
  refine eq_inv_of_mul_eq_one_left ?_
  rw [SU11.diskAct_def, SU11.diskAct_def, map_div₀]
  simp only [SU11.circleDenominator_def, mul_zero, zero_add, map_add, map_mul, conj_conj] at hz' ⊢
  field_simp
  linear_combination g.entryA_mul_conj_sub_entryB_mul_conj

/-- **Reproducing property of the Bergman kernel.** For `k ≥ 2`, a function `h` holomorphic on the
unit disc and integrable for the weighted Bergman measure satisfies
`∫ (1 - w conj z) ^ (-k) h(z) dμ(z) = h(w)` for `|w| < 1`. -/
theorem integral_kernel_mul_bergmanMeasure {k : ℕ} (hk : 2 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hint : Integrable h (bergmanMeasure k)) {w : ℂ}
    (hw : ‖w‖ < 1) :
    ∫ z, (1 - w * conj z) ^ (-(k : ℤ)) * h z ∂bergmanMeasure k = h w := by
  obtain ⟨g, rfl⟩ := SU11.exists_diskAct_zero_eq hw
  have ha : conj g.entryA ^ (-(k : ℤ)) ≠ 0 :=
    zpow_ne_zero _ ((map_ne_zero _).2 (norm_ne_zero_iff.1 g.norm_entryA_pos.ne'))
  set f : ℂ → ℂ := fun z ↦
    conj g.entryA ^ (-(k : ℤ)) * ((1 - g.diskAct 0 * conj z) ^ (-(k : ℤ)) * h z) with hf
  have hfint : Integrable f (bergmanMeasure k) :=
    (hint.mul_of_top_right (memLp_top_kernel k hw)).const_mul _
  have hd : Measurable fun z ↦ ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) := by fun_prop
  have hfin : ∀ᵐ z ∂bergmanMeasure k, ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) < ∞ :=
    ae_of_all _ fun z ↦ by finiteness
  -- The factor of the transformation law turns `f` at the moved point into `T(g) h`.
  have hkey : (fun z ↦ (‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k)).toReal • f (g.diskAct z))
      =ᵐ[bergmanMeasure k] SU11.discreteAction k g h := by
    filter_upwards [ae_mem_bergmanMeasure k] with z hz
    have hz0 := g.circleDenominator_ne_zero (mem_ball_zero_iff.1 hz).le
    have hz0' : conj (g.circleDenominator z) ≠ 0 := (map_ne_zero _).2 hz0
    simp only [hf, SU11.discreteAction_def]
    rw [← mul_assoc, ← mul_zpow, one_sub_diskAct_zero_mul_conj_diskAct g hz0, ENNReal.toReal_pow,
      toReal_eNorm, pow_mul, ← normSq_eq_norm_sq, Complex.real_smul, ofReal_pow, ← mul_conj,
      ← mul_assoc, inv_zpow, zpow_neg, zpow_neg, inv_inv, zpow_natCast, zpow_natCast, mul_pow,
      map_inv₀, inv_pow, inv_pow, mul_assoc _ (_)⁻¹, inv_mul_cancel₀ (pow_ne_zero k hz0'),
      mul_one]
  have hmp := SU11.measurePreserving_diskAct k g
  have hTint : Integrable (SU11.discreteAction k g h) (bergmanMeasure k) :=
    ((integrable_withDensity_iff_integrable_smul' hd hfin).1
      ((hmp.integrable_comp hfint.aestronglyMeasurable).2 hfint)).congr hkey
  have hmain : ∫ z, f z ∂bergmanMeasure k = SU11.discreteAction k g h 0 := by
    rw [← integral_bergmanMeasure_of_differentiableOn hk
      (SU11.differentiableOn_discreteAction k g hh) hTint, ← integral_congr_ae hkey,
      ← integral_withDensity_eq_integral_toReal_smul hd hfin,
      ← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfint.1),
      hmp.map_eq]
  rw [hf, integral_const_mul, SU11.discreteAction_def, SU11.circleDenominator_def, mul_zero,
    zero_add] at hmain
  exact mul_left_cancel₀ ha hmain

/-- **The Bergman kernel of the unit disc.** When the weighted Bergman measure of exponent `k` is a
Bergman measure for the disc, that is for `k ≥ 2`
(`TauCeti.isBergmanMeasure_bergmanMeasure_iff`), the reproducing kernel of the weighted Bergman
space of the disc is `(1 - z conj w) ^ (-k)`. -/
theorem kernel_weightedBergmanSpace_unitBall (k : ℕ)
    [IsBergmanMeasure (unitBallOpens ℂ) (bergmanMeasure k)] (z w : unitBallOpens ℂ) :
    RKHS.kernel (weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) z w 1 =
      (1 - (z : ℂ) * conj (w : ℂ)) ^ (-(k : ℤ)) := by
  have hk : 2 ≤ k := isBergmanMeasure_bergmanMeasure_iff.1 inferInstance
  have hw : ‖(w : ℂ)‖ < 1 := mem_unitBallOpens.1 w.property
  set K : ℂ → ℂ := fun x ↦ (1 - x * conj (w : ℂ)) ^ (-(k : ℤ)) with hK
  have hconj (x : ℂ) : conj (K x) = (1 - (w : ℂ) * conj x) ^ (-(k : ℤ)) := by
    simp [hK, mul_comm]
  have hKd : DifferentiableOn ℂ K (unitBallOpens ℂ) := by
    refine DifferentiableOn.zpow (by fun_prop) (Or.inl fun x hx ↦ sub_ne_zero.2 fun h ↦ ?_)
    have h1 := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    exact ((mul_le_of_le_one_right (norm_nonneg x) hw.le).trans_lt (mem_unitBallOpens.1 hx)).ne' h1
  have hKm : MemLp K 2 (bergmanMeasure k) :=
    ((memLp_top_kernel k hw).mono_exponent le_top).congr_norm
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ by rw [← hconj, Complex.norm_conj])
  have hker : RKHS.kerFun (weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) w 1 =
      WeightedBergmanSpace.of K hKd hKm := by
    refine ext_inner_right ℂ fun u ↦ ?_
    have hu := WeightedBergmanSpace.coeFn_ae_eq_representative u
    have hint : Integrable (WeightedBergmanSpace.representative u) (bergmanMeasure k) :=
      (((Lp.memLp (u : Lp ℂ 2 (bergmanMeasure k))).ae_eq hu).integrable one_le_two)
    rw [WeightedBergmanSpace.kerFun_one_inner, Submodule.coe_inner, L2.inner_def,
      ← integral_kernel_mul_bergmanMeasure hk (by
        simpa using WeightedBergmanSpace.differentiableOn_representative u) hint hw]
    refine integral_congr_ae ?_
    filter_upwards [hu, WeightedBergmanSpace.coeFn_of K hKd hKm] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, hconj, mul_comm]
  rw [← WeightedBergmanSpace.representative_kerFun, hker,
    WeightedBergmanSpace.representative_of _ _ _ z.property]

end TauCeti
