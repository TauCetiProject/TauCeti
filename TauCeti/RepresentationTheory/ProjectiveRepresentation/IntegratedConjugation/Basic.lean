/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FullMeasure

/-!
# Integrated conjugation by a projective unitary lift

Write `α x A = U x * A * (U x)⋆`. An operator orbit need only be strongly continuous,
so we define `f ⋆ A` by integrating `f x • α x A u` for each vector `u`, using
`TauCeti.weightedStrongIntegralL1`. The result depends continuously and bilinearly on
the scalar weight in L¹ and the bounded operator in operator norm. Matrix testing puts the
operator in the second (linear) slot of the inner product.

For a left Haar measure the average intertwines left translation and conjugation.
Consequently the averaged operator has a norm-continuous orbit and iteration of averages
corresponds to convolution of weights. This uses the L¹-valued integral of translates as in
`MeasureTheory.Lp.convolutionL_assoc`.

## References

* S. Halvdansson, *Quantum harmonic analysis on locally compact groups*,
  arXiv:2210.08314v2, §3.1, Definition 3.3, p. 9. There the action on trace-class operators
  is by the inverse unitary and the measure is right Haar. Here we work on all bounded
  operators and relate the two conventions by inversion.
-/

public noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexOrder Topology

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H) {μ : Measure G} [μ.InnerRegularCompactLTTop]

section StrongIntegral

variable [OpensMeasurableSpace G]

omit [OpensMeasurableSpace G] [μ.InnerRegularCompactLTTop] in
private theorem conjStarAlgAut_bound (A : H →L[ℂ] H) (u : H) :
    ∀ᵐ x ∂μ, ‖D.conjStarAlgAut x A u‖ ≤ ‖A‖ * ‖u‖ :=
  .of_forall fun x ↦ (D.conjStarAlgAut x A).le_of_opNorm_le
    (D.norm_conjStarAlgAut_apply x A).le u

/-- The weighted conjugation orbit of each vector is Bochner integrable. -/
theorem integrable_smul_conjStarAlgAut_apply {f : G → ℂ} (hf : Integrable f μ)
    (A : H →L[ℂ] H) (u : H) :
    Integrable (fun x ↦ f x • D.conjStarAlgAut x A u) μ := by
  refine (hf.norm.mul_const (‖A‖ * ‖u‖)).mono' ?_ ?_
  · refine hf.aefinStronglyMeasurable.aestronglyMeasurable_of_restrict
      (hf.1.restrict.smul ?_) (.of_forall fun x hx ↦ by simp [hx])
    exact (D.continuous_conjStarAlgAut_apply A u).continuousOn.aestronglyMeasurable_of_ae_mem
      (.of_forall fun _ ↦ Set.mem_univ _)
  · filter_upwards [D.conjStarAlgAut_bound (μ := μ) A u] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

omit [μ.InnerRegularCompactLTTop] in
/-- Matrix tests of the weighted orbit are integrable. -/
theorem integrable_mul_inner_conjStarAlgAut_apply {f : G → ℂ}
    (hf : Integrable f μ) (A : H →L[ℂ] H) (u v : H) :
    Integrable (fun x ↦ f x * ⟪v, D.conjStarAlgAut x A u⟫_ℂ) μ := by
  refine hf.mul_bdd (c := ‖v‖ * (‖A‖ * ‖u‖))
    (continuous_const.inner (D.continuous_conjStarAlgAut_apply A u)).aestronglyMeasurable ?_
  filter_upwards [D.conjStarAlgAut_bound (μ := μ) A u] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg v))

variable (μ) in
private def integratedConjugationLinear :
    (H →L[ℂ] H) →ₗ[ℂ] (G →₁[μ] ℂ) →L[ℂ] H →L[ℂ] H where
  toFun A := weightedStrongIntegralL1 (fun x ↦ D.conjStarAlgAut x A) μ
    (fun f ↦ D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn f) A)
    ⟨‖A‖, norm_nonneg A, D.conjStarAlgAut_bound A⟩
  map_add' A B := by
    ext f u
    simp only [add_apply, weightedStrongIntegralL1_apply]
    rw [← integral_add (D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn f) A u)
      (D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn f) B u)]
    simp only [map_add, add_apply, smul_add]
  map_smul' c A := by
    ext f u
    simp only [RingHom.id_apply, smul_apply, weightedStrongIntegralL1_apply]
    rw [← integral_smul]
    simp only [map_smul, smul_apply, smul_comm c]

private theorem norm_integratedConjugationLinear_apply_le (A : H →L[ℂ] H) :
    ‖D.integratedConjugationLinear μ A‖ ≤ 1 * ‖A‖ := by
  rw [one_mul, integratedConjugationLinear, LinearMap.coe_mk, AddHom.coe_mk]
  exact norm_weightedStrongIntegralL1_le _ μ _ (norm_nonneg A) (D.conjStarAlgAut_bound A)

variable (μ) in
/-- The continuous bilinear average `(f, A) ↦ f ⋆ A` of the conjugation action, defined
by the strong operator integral. -/
def integratedConjugation :
    (G →₁[μ] ℂ) →L[ℂ] (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H :=
  let F : (H →L[ℂ] H) →L[ℂ] (G →₁[μ] ℂ) →L[ℂ] H →L[ℂ] H :=
    LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := H →L[ℂ] H)
      (F := (G →₁[μ] ℂ) →L[ℂ] H →L[ℂ] H) (D.integratedConjugationLinear μ) 1
      (D.norm_integratedConjugationLinear_apply_le (μ := μ))
  F.flip

/-- Evaluation of the averaged operator on a vector. -/
theorem integratedConjugation_apply (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) (u : H) :
    D.integratedConjugation μ f A u = ∫ x, f x • D.conjStarAlgAut x A u ∂μ := by
  rw [integratedConjugation, ContinuousLinearMap.flip_apply, LinearMap.mkContinuous_apply,
    integratedConjugationLinear, LinearMap.coe_mk, AddHom.coe_mk, weightedStrongIntegralL1_apply]

/-- Averaging with the class of an integrable function uses the given representative. -/
@[simp]
theorem integratedConjugation_toL1_apply {f : G → ℂ} (hf : Integrable f μ)
    (A : H →L[ℂ] H) (u : H) :
    D.integratedConjugation μ (hf.toL1 f) A u = ∫ x, f x • D.conjStarAlgAut x A u ∂μ := by
  rw [integratedConjugation_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- Averaging the identity operator multiplies it by the total mass. -/
@[simp]
theorem integratedConjugation_one (f : G →₁[μ] ℂ) :
    D.integratedConjugation μ f 1 = (∫ x, f x ∂μ) • (1 : H →L[ℂ] H) := by
  ext u
  simp only [integratedConjugation_apply, _root_.map_one, integral_smul_const, smul_apply]

/-- The average is unchanged by a continuous normalized change of phase. -/
@[simp]
theorem integratedConjugation_rephase [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) :
    (D.rephase c hc hc₁).integratedConjugation μ = D.integratedConjugation μ := by
  ext f A u
  simp only [integratedConjugation_apply, conjStarAlgAut_rephase]

/-- Testing the averaged operator against two vectors. -/
theorem inner_integratedConjugation_apply (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) (u v : H) :
    ⟪v, D.integratedConjugation μ f A u⟫_ℂ = ∫ x, f x * ⟪v, D.conjStarAlgAut x A u⟫_ℂ ∂μ := by
  rw [integratedConjugation_apply,
    ← integral_inner (D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn f) A u)]
  simp only [inner_smul_right]

/-- The product of the L¹ and operator norms bounds the operator norm of the average. -/
theorem norm_integratedConjugation_apply_le (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) :
    ‖D.integratedConjugation μ f A‖ ≤ ‖f‖ * ‖A‖ := by
  rw [integratedConjugation, ContinuousLinearMap.flip_apply, LinearMap.mkContinuous_apply, mul_comm]
  exact (D.integratedConjugationLinear μ A).le_of_opNorm_le
    (by simpa only [one_mul] using D.norm_integratedConjugationLinear_apply_le (μ := μ) A) f

/-- Cache the canonical normed additive group of operators on bounded operators to
keep typeclass search within its depth bound when taking the bilinear norm. -/
local instance instNormedAddCommGroupEndEnd :
    NormedAddCommGroup ((H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) := inferInstance

/-- Cache the corresponding complex normed space for the bilinear norm estimate. -/
local instance instNormedSpaceEndEnd :
    NormedSpace ℂ ((H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) := inferInstance

/-- The integrated action is contractive as a bilinear map. -/
theorem norm_integratedConjugation_le :
    ‖D.integratedConjugation μ‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f A ↦ by
    simpa only [one_mul] using D.norm_integratedConjugation_apply_le f A

/-- The strong integral agrees with the operator-norm Bochner integral whenever the
weighted operator orbit itself is integrable. -/
theorem integratedConjugation_eq_integral {f : G →₁[μ] ℂ} {A : H →L[ℂ] H}
    (h : Integrable (fun x ↦ f x • D.conjStarAlgAut x A) μ) :
    D.integratedConjugation μ f A = ∫ x, f x • D.conjStarAlgAut x A ∂μ := by
  ext u
  rw [integratedConjugation_apply, ContinuousLinearMap.integral_apply h]
  simp only [smul_apply]

/-- Taking the adjoint conjugates the weight pointwise, with no inversion of the argument. -/
theorem adjoint_integratedConjugation (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (D.integratedConjugation μ f A) =
      D.integratedConjugation μ (star f) (ContinuousLinearMap.adjoint A) := by
  ext u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    inner_integratedConjugation_apply, inner_integratedConjugation_apply, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f] with x hx
  rw [hx, Pi.star_apply, RCLike.star_def, map_mul, inner_conj_symm,
    conjStarAlgAut_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Averaging a positive operator with a nonnegative weight gives a positive operator. -/
theorem isPositive_integratedConjugation {f : G →₁[μ] ℂ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    {A : H →L[ℂ] H} (hA : A.IsPositive) : (D.integratedConjugation μ f A).IsPositive := by
  have hf' : star f = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star f, hf] with x hx hx'
    rw [hx, Pi.star_apply, hx'.star_eq]
  have h : IsSelfAdjoint (D.integratedConjugation μ f A) := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_integratedConjugation,
      hf', ← ContinuousLinearMap.star_eq_adjoint, hA.isSelfAdjoint.star_eq]
  refine (ContinuousLinearMap.isPositive_iff' _).2 ⟨h, fun u ↦ ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    h.star_eq, inner_integratedConjugation_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf] with x hx
  exact mul_nonneg hx (((D.isPositive_conjStarAlgAut_apply_iff x A).2 hA).inner_nonneg_right u)

/-- Bounded L¹ weights of unit mass supported in shrinking identity neighbourhoods
recover any bounded operator in the strong operator topology. -/
theorem tendsto_integratedConjugation_apply {ι : Type*} {l : Filter ι}
    {f : ι → G →₁[μ] ℂ} {C : ℝ} (hmass : ∀ᶠ i in l, ∫ x, f i x ∂μ = 1)
    (hbdd : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hsupp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ x ∂μ, x ∉ U → f i x = 0)
    (A : H →L[ℂ] H) (u : H) :
    Tendsto (fun i ↦ D.integratedConjugation μ (f i) A u) l (𝓝 (A u)) := by
  simp_rw [integratedConjugation_apply]
  refine tendsto_integral_smul_of_tendsto hmass hbdd hsupp (.of_forall fun i ↦
    (D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn (f i)) A u).1) ?_
  simpa only [conjStarAlgAut_apply_apply, map_one, inv_one, StrongUnitary.one_apply] using
    (D.continuous_conjStarAlgAut_apply A u).tendsto 1

/-- Positive approximate identities converge strongly, without a separate norm bound. -/
theorem tendsto_integratedConjugation_apply_of_nonneg {ι : Type*} {l : Filter ι}
    {f : ι → G →₁[μ] ℂ} (hf : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hmass : ∀ᶠ i in l, ∫ x, f i x ∂μ = 1)
    (hsupp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ x ∂μ, x ∉ U → f i x = 0)
    (A : H →L[ℂ] H) (u : H) :
    Tendsto (fun i ↦ D.integratedConjugation μ (f i) A u) l (𝓝 (A u)) := by
  refine D.tendsto_integratedConjugation_apply (C := 1) hmass ?_ hsupp A u
  filter_upwards [hf, hmass] with i hi hi'
  rw [L1.norm_eq_integral_norm]
  have h : ∫ x, ‖f i x‖ ∂μ = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_one, ← hi']
    exact integral_congr_ae (hi.mono fun x hx ↦ RCLike.norm_of_nonneg' hx)
  exact h.le

/-- The right-Haar vector integrand with the inverse conjugation action is integrable.
For left Haar `μ`, the measure `μ.inv` is right Haar. -/
theorem integrable_smul_conjStarAlgAut_inv_apply [MeasurableInv G]
    {f : G → ℂ} (hf : Integrable f μ.inv) (A : H →L[ℂ] H) (u : H) :
    Integrable (fun x ↦ f x • D.conjStarAlgAut x⁻¹ A u) μ.inv := by
  have hf' := (integrable_map_equiv (μ := μ) (MeasurableEquiv.inv G) f).mp hf
  refine (integrable_map_equiv (μ := μ) (MeasurableEquiv.inv G) _).mpr ?_
  simpa only [Function.comp_def, MeasurableEquiv.inv_apply, inv_inv] using
    D.integrable_smul_conjStarAlgAut_apply hf' A u

/-- Inversion turns a right average of `β x A = (U x)⋆ * A * U x = α x⁻¹ A` into a
left average with the reflected weight. Pushing the measure forward introduces no
modular factor, even for a non-unimodular group. -/
theorem integratedConjugation_comp_inv_apply [MeasurableInv G] (f : G →₁[μ.inv] ℂ)
    (A : H →L[ℂ] H) (u : H) :
    D.integratedConjugation μ
      (Lp.compMeasurePreserving Inv.inv ⟨measurable_inv, μ.inv_def.symm⟩ f) A u =
      ∫ x, f x • D.conjStarAlgAut x⁻¹ A u ∂μ.inv := by
  rw [integratedConjugation_apply]
  refine Eq.trans ?_ (integral_map_equiv (μ := μ) (MeasurableEquiv.inv G)
    (fun x ↦ f x • D.conjStarAlgAut x⁻¹ A u)).symm
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (show MeasurePreserving Inv.inv μ μ.inv from ⟨measurable_inv, μ.inv_def.symm⟩)] with x hx
  simp only [hx, Function.comp_apply, MeasurableEquiv.inv_apply, inv_inv]

variable [μ.IsMulLeftInvariant]

/-- Left translating the weight conjugates the average. -/
theorem integratedConjugation_leftTranslation [MeasurableMul G] (y : G)
    (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) :
    D.integratedConjugation μ (Lp.leftTranslation μ 1 ℂ y f) A =
      D.conjStarAlgAut y (D.integratedConjugation μ f A) := by
  ext u
  rw [integratedConjugation_apply, conjStarAlgAut_apply_apply, integratedConjugation_apply,
    ← integral_mul_left_eq_self
      (fun x ↦ Lp.leftTranslation μ 1 ℂ y f x • D.conjStarAlgAut x A u) y]
  rw [← StrongUnitary.toCLM_apply (D y), ← (D y).toCLM.integral_comp_comm
    (D.integrable_smul_conjStarAlgAut_apply (L1.integrable_coeFn f) A ((D y)⁻¹ u))]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_mul_left μ y).quasiMeasurePreserving.ae
    (Lp.coeFn_leftTranslation (𝕜 := ℂ) y f)] with x hx
  rw [hx, inv_mul_cancel_left, conjStarAlgAut_mul_apply, conjStarAlgAut_apply_apply, map_smul]
  simp only [StrongUnitary.toCLM_apply]

end StrongIntegral

variable [μ.IsMulLeftInvariant] [IsTopologicalGroup G] [IsLocallyFiniteMeasure μ] [BorelSpace G]

/-- The orbit of an averaged operator is continuous in operator norm, even when the
original operator has only a strongly continuous orbit. -/
@[fun_prop]
theorem continuous_conjStarAlgAut_integratedConjugation (f : G →₁[μ] ℂ) (A : H →L[ℂ] H) :
    Continuous fun x ↦ D.conjStarAlgAut x (D.integratedConjugation μ f A) := by
  simp_rw [← integratedConjugation_leftTranslation]
  exact ((D.integratedConjugation μ).flip A).continuous.comp
    (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top f)

/-- Iterating averages convolves the weights in the same order. -/
theorem integratedConjugation_convolutionL (f g : G →₁[μ] ℂ) (A : H →L[ℂ] H) :
    D.integratedConjugation μ (Lp.convolutionL μ 1 ENNReal.one_ne_top f g) A =
      D.integratedConjugation μ f (D.integratedConjugation μ g A) := by
  have hint := ((D.integratedConjugation μ).flip A).integral_comp_comm
    (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn f) g)
  simp only [ContinuousLinearMap.flip_apply, map_smul, integratedConjugation_leftTranslation]
    at hint
  rw [Lp.convolutionL_apply, ← hint]
  refine (D.integratedConjugation_eq_integral ?_).symm
  exact (L1.integrable_coeFn f).smul_bdd_of_continuous ‖D.integratedConjugation μ g A‖
    (D.continuous_conjStarAlgAut_integratedConjugation g A)
    (.of_forall fun x ↦ (D.norm_conjStarAlgAut_apply x _).le)

end TauCeti.ProjectiveUnitaryLift
