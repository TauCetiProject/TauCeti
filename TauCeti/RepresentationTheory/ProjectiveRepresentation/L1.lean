/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.L1
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Unimodular
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# The integrated representation of a projective unitary lift

Let `U : G → U(H)` be a strongly continuous projective unitary lift with multiplier `m`, so that
`U x * U y = m x y • U (x * y)`. An integrable weight `f` on `G` acts on `H` by the **integrated
operator**

`I(f) u = ∫ x, f x • U x u ∂μ`,

and `I` is a contractive linear map from `L¹(G, μ)` to the bounded operators. For a left Haar
measure it is a `⋆`-representation of `L¹(G, μ)` with the product and involution twisted by `m`,

`(f ∗ₘ g)(x) = ∫ y, f y * g (y⁻¹ * x) * m y (y⁻¹ * x) ∂μ`,
`f^{∗ₘ}(x) = δ(x) * conj (m x x⁻¹ * f x⁻¹)`,

where `δ` is Mathlib's modular character, which is `1` when `μ` is also right invariant, in
particular on an abelian group.

These are the twisted convolution and involution of a central multiplier cocycle, for the trivial
action of `G` on `ℂ` and the cocycle `D.centralCocycle` with value `m x y` at `(x, y)`. The
unitaries of the lift and the scalar operators form a twisted covariant pair
`D.centralCovariantPair` for this cocycle, and `I` is its integrated form. So the Banach
`⋆`-algebra structure of `L¹(G, μ)`, including associativity, the bound `‖f ∗ₘ g‖ ≤ ‖f‖ * ‖g‖` and
isometry of the involution, is that of `TauCeti.CStarAction.CentralCocycle.convolutionL1` and
`TauCeti.CStarAction.CentralCocycle.involutionL1` at `D.centralCocycle`.

## Main definitions

* `TauCeti.ProjectiveUnitaryLift.centralCocycle`: the multiplier of a lift as a central cocycle
  for the trivial action on `ℂ`.
* `TauCeti.ProjectiveUnitaryLift.centralCovariantPair`: the twisted covariant pair of a lift.
* `TauCeti.ProjectiveUnitaryLift.integratedOperatorL1`: the integrated operator `f ↦ I(f)`.

## Main statements

* `TauCeti.ProjectiveUnitaryLift.integratedOperatorL1_apply`,
  `TauCeti.ProjectiveUnitaryLift.inner_integratedOperatorL1_apply`: the strong and weak formulas.
* `TauCeti.ProjectiveUnitaryLift.norm_integratedOperatorL1_apply_le`: `‖I(f)‖ ≤ ‖f‖₁`.
* `TauCeti.ProjectiveUnitaryLift.integratedOperatorL1_convolutionL1`: `I(f ∗ₘ g) = I(f) * I(g)`.
* `TauCeti.ProjectiveUnitaryLift.integratedOperatorL1_involutionL1`: `I(f^{∗ₘ}) = I(f)⋆`.
* `TauCeti.ProjectiveUnitaryLift.centralCocycle_convolutionL1_toL1_ae_eq`,
  `TauCeti.ProjectiveUnitaryLift.centralCocycle_involutionL1_toL1_ae_eq`: the twisted operations
  on integrable representatives.
* `TauCeti.ProjectiveUnitaryLift.integratedOperatorL1_rephase`: rephasing the lift by `c` amounts
  to multiplying the weight by `c`.
* `TauCeti.ProjectiveUnitaryLift.mem_closure_range_integratedOperatorL1_apply`: the integrated
  representation is nondegenerate.

## References

* Robert Fulsche and Niklas Galke, *Quantum Harmonic Analysis on locally compact abelian groups*,
  [arXiv:2308.02078v3](https://arxiv.org/abs/2308.02078), Definition 6.18, p. 34, for the
  integrated operator; the displayed adjoint formula and Proposition 6.19, p. 35, for the
  `⋆`-algebra laws on an abelian group.
* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2, for twisted covariant pairs.
-/

public noncomputable section

open MeasureTheory TauCeti.CStarAction
open scoped ComplexConjugate InnerProductSpace MultiplierAlgebra

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H)

/-! ### The cocycle and the twisted covariant pair of a lift -/

/-- The multiplier `m` of a projective unitary lift, as a normalized continuous central cocycle for
the trivial action on `ℂ`: its value at `(x, y)` is the scalar `m x y`. -/
def centralCocycle : CentralCocycle (trivial : CStarAction G ℂ) :=
  .scalar trivial (fun x y ↦ circleEquivUnitary (D.multiplier x y)) (by simp) (by simp)
    (fun x y z ↦ by rw [← map_mul, ← map_mul, ← D.multiplier_mul_mul, mul_comm])
    (by have := D.continuous_multiplier; fun_prop)

@[simp]
theorem centralCocycle_value (x y : G) :
    D.centralCocycle.value x y = circleEquivUnitary (D.multiplier x y) • 1 :=
  CentralCocycle.scalar_value ..

/-- The central cocycle of a lift is trivial exactly when its multiplier is, that is, when the lift
comes from a strongly continuous unitary representation by `ofContinuousMonoidHom`. -/
@[simp]
theorem centralCocycle_eq_one_iff : D.centralCocycle = 1 ↔ D.multiplier = 1 := by
  refine ⟨fun h ↦ funext₂ fun x y ↦ Circle.ext ?_, fun h ↦ CentralCocycle.ext fun x y ↦ by simp [h]⟩
  simpa [Submonoid.smul_def] using congr((($h).value x y : 𝓜(ℂ, ℂ)).fst 1)

/-- The unitaries of a projective unitary lift, together with the scalar operators, form a twisted
covariant pair for the trivial action on `ℂ` and the central cocycle of the lift. -/
def centralCovariantPair : CentralCovariantPair H trivial D.centralCocycle :=
  .ofScalar trivial _ _ _ _ _ (StarAlgHom.ofId ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom
    (NonUnitalStarAlgHom.isNondegenerate_of_map_one (by simp)) (fun x ↦ (D x).toUnitary)
    (by simp) (by simpa using D.continuous_apply)
    (fun x z ↦ by simp [Algebra.algebraMap_eq_smul_one])
    fun x y ↦ Subtype.ext <| by
      rw [← StrongUnitary.toUnitary_mul, D.mul_eq, StrongUnitary.circle_smul_def,
        StrongUnitary.coe_toUnitary, StrongUnitary.toCLM_smul, Unitary.coe_smul,
        (D (x * y)).coe_toUnitary, Submonoid.smul_def]

@[simp]
theorem centralCovariantPair_pi_apply (z : ℂ) : D.centralCovariantPair.pi z = z • 1 :=
  (DFunLike.congr_fun (CentralCovariantPair.ofScalar_pi ..) z).trans <| by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem centralCovariantPair_unitaryMap (x : G) :
    D.centralCovariantPair.unitaryMap x = (D x).toUnitary :=
  congrFun (CentralCovariantPair.ofScalar_unitaryMap ..) x

/-! ### The integrated operator -/

section IntegratedOperator

variable [MeasurableSpace G] {μ : Measure G}

/-- The matrix coefficients of the lift are integrable against every integrable weight. -/
theorem integrable_mul_inner_apply [OpensMeasurableSpace G] {f : G → ℂ} (hf : Integrable f μ)
    (v u : H) : Integrable (fun x ↦ f x * ⟪v, D x u⟫_ℂ) μ :=
  hf.mul_bdd (c := ‖v‖ * ‖u‖) (continuous_const.inner (D.continuous_apply u)).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans_eq (by simp))

variable [BorelSpace G] [R1Space G] [μ.InnerRegularCompactLTTop]

/-- The orbits of the lift are Bochner integrable against every integrable weight. -/
theorem integrable_smul_apply {f : G → ℂ} (hf : Integrable f μ) (u : H) :
    Integrable (fun x ↦ f x • D x u) μ := by
  simpa using D.centralCovariantPair.integrable_integrand_of_integrable hf u

variable (μ) in
/-- The **integrated representation** of a projective unitary lift: the bounded linear map sending
an integrable weight `f` to the operator `u ↦ ∫ x, f x • U x u ∂μ` on `H`. -/
def integratedOperatorL1 : (G →₁[μ] ℂ) →L[ℂ] H →L[ℂ] H :=
  D.centralCovariantPair.integratedOperatorBochnerL1 μ

/-- The integrated representation of a lift is the integrated form of its twisted covariant
pair. -/
theorem integratedOperatorL1_def :
    D.integratedOperatorL1 μ = D.centralCovariantPair.integratedOperatorBochnerL1 μ :=
  (rfl)

/-- The integrated operator acts on a vector by integrating its orbit against the weight. -/
theorem integratedOperatorL1_apply (f : G →₁[μ] ℂ) (u : H) :
    D.integratedOperatorL1 μ f u = ∫ x, f x • D x u ∂μ := by
  simp [integratedOperatorL1_def, CentralCovariantPair.integratedOperatorBochnerL1_apply]

/-- The integrated operator of the class of an integrable function `f` can be computed with `f`
itself. -/
@[simp]
theorem integratedOperatorL1_toL1_apply {f : G → ℂ} (hf : Integrable f μ) (u : H) :
    D.integratedOperatorL1 μ (hf.toL1 f) u = ∫ x, f x • D x u ∂μ := by
  simp [integratedOperatorL1_def]

/-- The matrix coefficients of the integrated operator are the integrals of the matrix coefficients
of the lift against the weight. -/
theorem inner_integratedOperatorL1_apply (f : G →₁[μ] ℂ) (v u : H) :
    ⟪v, D.integratedOperatorL1 μ f u⟫_ℂ = ∫ x, f x * ⟪v, D x u⟫_ℂ ∂μ := by
  simpa [integratedOperatorL1_def, inner_smul_right] using
    D.centralCovariantPair.inner_integratedOperatorBochnerL1_apply f v u

/-- The operator norm of the integrated operator is at most the `L¹` norm of the weight. -/
theorem norm_integratedOperatorL1_apply_le (f : G →₁[μ] ℂ) :
    ‖D.integratedOperatorL1 μ f‖ ≤ ‖f‖ :=
  D.centralCovariantPair.norm_integratedOperatorBochnerL1_apply_le f

variable (μ) in
/-- The integrated representation is a contraction from `L¹` to the bounded operators. -/
theorem norm_integratedOperatorL1_le : ‖D.integratedOperatorL1 μ‖ ≤ 1 :=
  D.centralCovariantPair.norm_integratedOperatorBochnerL1_le μ

/-- The integrated operator with weight `f` of the lift `x ↦ c x • U x` is the integrated operator
of `U` with weight `c * f`. -/
theorem integratedOperatorL1_rephase [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) (f : G →₁[μ] ℂ) :
    (D.rephase c hc hc₁).integratedOperatorL1 μ f =
      D.integratedOperatorL1 μ (Lp.mulUnimodularₗᵢ ℂ 1 (fun x ↦ (c x : ℂ))
        (by fun_prop : Continuous fun x ↦ (c x : ℂ)).aestronglyMeasurable
        (.of_forall fun x ↦ (c x).norm_coe) f) := by
  ext u
  rw [integratedOperatorL1_apply, integratedOperatorL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulUnimodularₗᵢ (p := 1)
    (by fun_prop : Continuous fun x ↦ (c x : ℂ)).aestronglyMeasurable
    (.of_forall fun x ↦ (c x).norm_coe) f] with x hx
  rw [hx, rephase_apply, StrongUnitary.circle_smul_apply, smul_eq_mul, mul_comm, mul_smul]

/-- The integrated representation is nondegenerate: for a locally finite measure that is positive
on nonempty open sets, every vector `u` is a limit of vectors `I(f) u`. -/
theorem mem_closure_range_integratedOperatorL1_apply [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] (u : H) :
    u ∈ closure (Set.range fun f : G →₁[μ] ℂ ↦ D.integratedOperatorL1 μ f u) := by
  simp only [integratedOperatorL1_apply]
  exact mem_closure_range_integral_smul (by simpa using (D.continuous_apply u).tendsto 1) fun f ↦
    (D.integrable_smul_apply (L1.integrable_coeFn f) u).1

end IntegratedOperator

/-! ### Twisted convolution and involution of weights -/

section Convolution

variable [MeasurableSpace G] {μ : Measure G}

/-- Convolution twisted by the cocycle of a lift with multiplier `m` is
`x ↦ ∫ y, f y * g (y⁻¹ * x) * m y (y⁻¹ * x) ∂μ`. -/
@[simp]
theorem centralCocycle_twistedConvolution (f g : G → ℂ) (x : G) :
    twistedConvolution D.centralCocycle μ f g x =
      ∫ y, f y * g (y⁻¹ * x) * D.multiplier y (y⁻¹ * x) ∂μ :=
  (scalar_twistedConvolution ..).trans <| by simp [mul_comm]

variable [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

section Algebra

variable [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

/-- **Product law** for the integrated representation: the composition `I(f) * I(g)` is the
integrated operator of the convolution of `f` and `g` twisted by the multiplier. -/
@[simp]
theorem integratedOperatorL1_convolutionL1 (f g : G →₁[μ] ℂ) :
    D.integratedOperatorL1 μ (D.centralCocycle.convolutionL1 μ f g) =
      D.integratedOperatorL1 μ f * D.integratedOperatorL1 μ g :=
  D.centralCovariantPair.integratedOperatorBochnerL1_convolutionL1 f g

/-- **Adjoint law** for the integrated representation: the adjoint of `I(f)` is the integrated
operator of the involution of `f` twisted by the multiplier. -/
@[simp]
theorem integratedOperatorL1_involutionL1 (f : G →₁[μ] ℂ) :
    D.integratedOperatorL1 μ (D.centralCocycle.involutionL1 μ f) =
      star (D.integratedOperatorL1 μ f) :=
  D.centralCovariantPair.integratedOperatorBochnerL1_involutionL1 f

end Algebra

variable [μ.IsMulLeftInvariant] [μ.Regular]

/-- For integrable `f` and `g`, the integrand of their convolution twisted by the multiplier is
integrable for almost every argument. -/
theorem ae_integrable_mul_mul_multiplier {f g : G → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f y * g (y⁻¹ * x) * D.multiplier y (y⁻¹ * x)) μ := by
  simpa [Submonoid.smul_def, mul_comm] using
    D.centralCocycle.ae_integrable_convolution_integrand hf hg

/-- The twisted product of the classes of two integrable functions `f` and `g` is represented by
`x ↦ ∫ y, f y * g (y⁻¹ * x) * m y (y⁻¹ * x) ∂μ`. -/
theorem centralCocycle_convolutionL1_toL1_ae_eq {f g : G → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    D.centralCocycle.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =ᵐ[μ]
      fun x ↦ ∫ y, f y * g (y⁻¹ * x) * D.multiplier y (y⁻¹ * x) ∂μ := by
  simpa only [← centralCocycle_twistedConvolution] using
    D.centralCocycle.convolutionL1_toL1_ae_eq hf hg

/-- The twisted involution of the class of an integrable function `f` is represented by
`x ↦ δ x * conj (m x x⁻¹ * f x⁻¹)`, where `δ` is the modular character. -/
theorem centralCocycle_involutionL1_toL1_ae_eq {f : G → ℂ} (hf : Integrable f μ) :
    D.centralCocycle.involutionL1 μ (hf.toL1 f) =ᵐ[μ]
      fun x ↦ (Measure.modularCharacter x : ℝ) * conj (D.multiplier x x⁻¹ * f x⁻¹) := by
  simpa [Submonoid.smul_def] using D.centralCocycle.involutionL1_toL1_ae_eq hf

/-- For a left and right invariant measure, for instance a Haar measure on an abelian group, the
twisted involution of the class of an integrable function `f` is represented by
`x ↦ conj (m x x⁻¹ * f x⁻¹)`. -/
theorem centralCocycle_involutionL1_toL1_ae_eq_of_isMulRightInvariant [μ.IsMulRightInvariant]
    {f : G → ℂ} (hf : Integrable f μ) :
    D.centralCocycle.involutionL1 μ (hf.toL1 f) =ᵐ[μ]
      fun x ↦ conj (D.multiplier x x⁻¹ * f x⁻¹) := by
  simpa [Submonoid.smul_def] using
    D.centralCocycle.involutionL1_toL1_ae_eq_of_isMulRightInvariant hf

end Convolution

end TauCeti.ProjectiveUnitaryLift
