/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc.Basic
public import TauCeti.RepresentationTheory.SU11.CircleModel
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# The holomorphic discrete series of `SU(1,1)` in the Bergman model

An element `g` of `SU(1,1)` with top row `(a, b)` acts on the unit disc on the right by
`z · g = (a z + conj b) / (b z + conj a)`. The holomorphic discrete series of weight `k` acts on
functions on the disc by `(T(g) h)(z) = (b z + conj a) ^ (-k) h(z · g)`, and the antiholomorphic one
with the conjugate factor. Both preserve the square norm for the weighted Bergman measure
`TauCeti.bergmanMeasure k`, and the holomorphic one preserves holomorphy, the other antiholomorphy.

## Main definitions

* `TauCeti.SU11.discreteAction`: the action `h ↦ (b z + conj a) ^ (-k) h(z · g)`.
* `TauCeti.SU11.antiDiscreteAction`: the action `h ↦ conj ((b z + conj a) ^ (-k)) h(z · g)`.

## Main results

* `TauCeti.SU11.measurePreserving_diskAct`: the weighted Bergman measure with the density
  `|b z + conj a| ^ (-2 k)` is carried to the weighted Bergman measure by `z ↦ z · g`.
* `TauCeti.SU11.discreteAction_isometry`: the disc is preserved, and the holomorphic action is
  multiplicative on it and preserves holomorphy and the square norm.
* `TauCeti.SU11.antiDiscreteAction_spec`: the same for the antiholomorphic action.
* `TauCeti.SU11.eLpNorm_discreteAction`, `TauCeti.SU11.memLp_discreteAction_iff`: the holomorphic
  action preserves the `L²` seminorm and square integrability for the weighted Bergman measure.
* `TauCeti.SU11.discreteAction_pow`: the holomorphic action on the monomials.
* `TauCeti.SU11.discreteAction_rotation`: the monomials `z ^ j` have weight `k / 2 + j`, the
  monomials `conj z ^ j` have weight `-(k / 2 + j)`.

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

/-- The holomorphic action preserves addition. -/
theorem discreteAction_add (k : ℕ) (g : SU11) (f h : ℂ → ℂ) :
    discreteAction k g (f + h) = discreteAction k g f + discreteAction k g h := by
  funext z
  simp only [discreteAction_def, Pi.add_apply, mul_add]

/-- The holomorphic action commutes with complex scalar multiplication. -/
theorem discreteAction_smul (k : ℕ) (g : SU11) (c : ℂ) (h : ℂ → ℂ) :
    discreteAction k g (c • h) = c • discreteAction k g h := by
  funext z
  simp only [discreteAction_def, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The holomorphic action on the monomial `z ^ j` is
`(a z + conj b) ^ j (b z + conj a) ^ (-(k + j))`. -/
theorem discreteAction_pow (k j : ℕ) (g : SU11) (z : ℂ) :
    discreteAction k g (fun w ↦ w ^ j) z =
      (entryA g * z + conj (entryB g)) ^ j * circleDenominator g z ^ (-((k + j : ℕ) : ℤ)) := by
  simp only [discreteAction_def, diskAct_def, div_pow, zpow_neg, zpow_natCast,
    pow_add, mul_inv]
  ring

/-- The image of `z ^ j` under a boost is the generating function
`(cosh(t/2) z + sinh(t/2)) ^ j (sinh(t/2) z + cosh(t/2)) ^ (-(k + j))`. -/
theorem discreteAction_boost_pow (k j : ℕ) (t : ℝ) (z : ℂ) :
    discreteAction k (boost t) (fun w ↦ w ^ j) z =
      ((Real.cosh (t / 2) : ℂ) * z + Real.sinh (t / 2)) ^ j *
        ((Real.sinh (t / 2) : ℂ) * z + Real.cosh (t / 2)) ^ (-((k + j : ℕ) : ℤ)) := by
  simp only [discreteAction_pow, circleDenominator_def, entryA_boost, entryB_boost, conj_ofReal]

/-- The rotation `k_α` acts on functions by `h ↦ e ^ {i k α / 2} h(e ^ {i α} z)` in the holomorphic
discrete series of weight `k`. -/
theorem discreteAction_rotation_apply (k : ℕ) (α : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    discreteAction k (rotation α) h z =
      Complex.exp ((k / 2 * α : ℝ) * I) * h (Complex.exp (α * I) * z) := by
  rw [discreteAction_def, circleDenominator_rotation, diskAct_rotation, ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

/-- The antiholomorphic action preserves addition. -/
theorem antiDiscreteAction_add (k : ℕ) (g : SU11) (f h : ℂ → ℂ) :
    antiDiscreteAction k g (f + h) = antiDiscreteAction k g f + antiDiscreteAction k g h := by
  funext z
  simp only [antiDiscreteAction_def, Pi.add_apply, mul_add]

/-- The antiholomorphic action commutes with complex scalar multiplication. -/
theorem antiDiscreteAction_smul (k : ℕ) (g : SU11) (c : ℂ) (h : ℂ → ℂ) :
    antiDiscreteAction k g (c • h) = c • antiDiscreteAction k g h := by
  funext z
  simp only [antiDiscreteAction_def, Pi.smul_apply, smul_eq_mul, mul_left_comm]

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
  rw [funext (discreteAction_def k g h)]
  exact ((differentiable_circleDenominator g).differentiableOn.zpow (Or.inl hne)).mul
    (hh.comp (differentiableOn_diskAct g) (bijOn_diskAct_ball g).mapsTo)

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
  have hdensity (c : ℝ) :
      c * (1 - ‖z‖ ^ 2) ^ m * ‖(circleDenominator g z)⁻¹‖ ^ (2 * (m + 2)) =
        ‖(circleDenominator g z ^ 2)⁻¹‖ ^ 2 * (c * (1 - ‖diskAct g z‖ ^ 2) ^ m) := by
    rw [one_sub_norm_diskAct_sq g (hne z hz)]
    simp only [norm_inv, norm_pow, inv_pow, div_pow]
    field_simp
    ring
  rw [(hasDerivAt_diskAct g (hne z hz)).deriv, ← mul_assoc, ← mul_assoc]
  apply congrArg (· * f (diskAct g z))
  simp only [Nat.add_sub_cancel, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity), hdensity]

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

/-- The holomorphic action preserves almost everywhere strong measurability for the weighted Bergman
measure. -/
private theorem aestronglyMeasurable_discreteAction {k : ℕ} {h : ℂ → ℂ} (g : SU11)
    (hh : AEStronglyMeasurable h (bergmanMeasure k)) :
    AEStronglyMeasurable (discreteAction k g h) (bergmanMeasure k) := by
  have hac : bergmanMeasure k ≪
      (bergmanMeasure k).withDensity fun z ↦ ‖(circleDenominator g z)⁻¹‖ₑ ^ (2 * k) := by
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    filter_upwards [ae_mem_bergmanMeasure k] with z hz
    simp [circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le]
  rw [funext (discreteAction_def k g h)]
  exact AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
    (hh.comp_quasiMeasurePreserving
      ((measurePreserving_diskAct k g).quasiMeasurePreserving.mono_left hac))

/-- The holomorphic action preserves and reflects almost everywhere strong measurability for the
weighted Bergman measure. -/
@[simp]
theorem aestronglyMeasurable_discreteAction_iff {k : ℕ} {g : SU11} {h : ℂ → ℂ} :
    AEStronglyMeasurable (discreteAction k g h) (bergmanMeasure k) ↔
      AEStronglyMeasurable h (bergmanMeasure k) := by
  refine ⟨fun hh ↦ (aestronglyMeasurable_discreteAction g⁻¹ hh).congr ?_,
    aestronglyMeasurable_discreteAction g⟩
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  rw [← discreteAction_mul k g⁻¹ g h (circleDenominator_ne_zero _ (mem_ball_zero_iff.1 hz).le),
    inv_mul_cancel, discreteAction_one]

/-- The holomorphic action preserves the `L²` seminorm of every function for the weighted Bergman
measure. -/
@[simp]
theorem eLpNorm_discreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    eLpNorm (discreteAction k g h) 2 (bergmanMeasure k) = eLpNorm h 2 (bergmanMeasure k) := by
  by_cases hh : AEStronglyMeasurable h (bergmanMeasure k)
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aestronglyMeasurable_discreteAction_iff.2 hh)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, lintegral_enorm_discreteAction_sq]
  · rw [eLpNorm_of_not_aestronglyMeasurable hh, eLpNorm_of_not_aestronglyMeasurable
      (aestronglyMeasurable_discreteAction_iff.not.2 hh)]

/-- A function is square integrable for the weighted Bergman measure if and only if its image under
the holomorphic action is. -/
@[simp]
theorem memLp_discreteAction_iff {k : ℕ} {g : SU11} {h : ℂ → ℂ} :
    MemLp (discreteAction k g h) 2 (bergmanMeasure k) ↔ MemLp h 2 (bergmanMeasure k) := by
  simp only [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_discreteAction]

/-- The antiholomorphic action preserves the square norm of every function for the weighted Bergman
measure, also when it is infinite. -/
theorem lintegral_enorm_antiDiscreteAction_sq (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    ∫⁻ z, ‖antiDiscreteAction k g h z‖ₑ ^ 2 ∂bergmanMeasure k =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂bergmanMeasure k := by
  simpa only [← conj_antiDiscreteAction, RCLike.eNorm_conj] using
    lintegral_enorm_discreteAction_sq k g fun z ↦ conj (h z)

private theorem star_antiDiscreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    star (antiDiscreteAction k g h) = discreteAction k g (star h) := by
  simpa only [Pi.star_def, Complex.star_def] using funext (conj_antiDiscreteAction k g h)

/-- The antiholomorphic action preserves and reflects almost everywhere strong measurability for
the weighted Bergman measure. -/
@[simp]
theorem aestronglyMeasurable_antiDiscreteAction_iff {k : ℕ} {g : SU11} {h : ℂ → ℂ} :
    AEStronglyMeasurable (antiDiscreteAction k g h) (bergmanMeasure k) ↔
      AEStronglyMeasurable h (bergmanMeasure k) := by
  rw [← AEStronglyMeasurable.star_iff, star_antiDiscreteAction,
    aestronglyMeasurable_discreteAction_iff, AEStronglyMeasurable.star_iff]

/-- The antiholomorphic action preserves the `L²` seminorm for the weighted Bergman measure. -/
@[simp]
theorem eLpNorm_antiDiscreteAction (k : ℕ) (g : SU11) (h : ℂ → ℂ) :
    eLpNorm (antiDiscreteAction k g h) 2 (bergmanMeasure k) = eLpNorm h 2 (bergmanMeasure k) := by
  rw [← eLpNorm_star, star_antiDiscreteAction,
    eLpNorm_discreteAction, eLpNorm_star]

/-- The antiholomorphic action preserves and reflects square integrability for the weighted
Bergman measure. -/
@[simp]
theorem memLp_antiDiscreteAction_iff {k : ℕ} {g : SU11} {h : ℂ → ℂ} :
    MemLp (antiDiscreteAction k g h) 2 (bergmanMeasure k) ↔ MemLp h 2 (bergmanMeasure k) := by
  simp only [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_antiDiscreteAction]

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
    rw [discreteAction_rotation_apply, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨funext key, funext fun z ↦ ?_⟩
  have h := congrArg conj (key z)
  rw [conj_discreteAction, map_mul, ← Complex.exp_conj] at h
  simpa only [map_mul, map_add, map_div₀, Complex.conj_natCast, Complex.conj_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_pow, mul_neg] using h

end SU11

end TauCeti
