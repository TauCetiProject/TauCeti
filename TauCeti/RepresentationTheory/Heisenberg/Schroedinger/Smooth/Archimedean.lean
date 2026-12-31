/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice.Smooth
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar

/-!
# Schwartz functions are smooth vectors of the archimedean Schrödinger model

In coefficient-first coordinates the Schrödinger orbit of a Schwartz function is
`(t, x, y) ↦ (u ↦ ψ (t + B u y + ½ B x y) φ (u + x))`. For a continuous unitary character
and a bilinear pairing on finite-dimensional real or complex spaces, this orbit is jointly
smooth in the underlying real coordinates after passage to `Lᵖ`, in particular in the Hilbert
model. The derivatives here are norm derivatives for the full Heisenberg action.

Multiplication by a Schwartz cutoff in the group coordinates turns the orbit into a single
Schwartz kernel in all variables. Indeed the translation is a linear shear, and the phase
has temperate growth. Smoothness then follows from `SchwartzMap.contDiff_apply_sliceRightCLM`.
Differentiating this kernel yields `LinearMap.schroedingerSchwartzDeriv`, a continuous linear
operator on Schwartz space for each choice of base point and differentiation directions.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, pp. 7–10.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§4.
-/

public noncomputable section

open MeasureTheory Multiplicative SchwartzMap TauCeti LineDeriv
open scoped ENNReal ContDiff Topology

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

variable {R X Y C F : Type*} [CommSemiring R] [Invertible (2 : R)] [SMul ℝ R]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [Module R X] [Module R Y] [Module R C]
  [IsScalarTower ℝ R X] [IsScalarTower ℝ R Y] [IsScalarTower ℝ R C]
  (B : X →ₗ[R] Y →ₗ[R] C) {ψ : AddChar C ℂ}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem hasTemperateGrowth_schroedingerPhase
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1) :
    (fun z : (C × X × Y) × X ↦
      ψ (z.1.1 + B z.2 z.1.2.2 + ⅟(2 : R) • B z.1.2.1 z.1.2.2)).HasTemperateGrowth := by
  let g := ContinuousLinearMap.fst ℝ (C × X × Y) X
  let xy := ContinuousLinearMap.snd ℝ C (X × Y) ∘L g
  let x := ContinuousLinearMap.fst ℝ X Y ∘L xy
  let y := ContinuousLinearMap.snd ℝ X Y ∘L xy
  let t := ContinuousLinearMap.fst ℝ C (X × Y) ∘L g
  have h (A : X →ₗ[R] Y →ₗ[R] C) {f : (C × X × Y) × X → X}
      (hf : f.HasTemperateGrowth) :
      (fun z ↦ A (f z) z.1.2.2).HasTemperateGrowth := by
    exact (A.restrictScalars₁₂ ℝ ℝ).toContinuousBilinearMap.bilinear_hasTemperateGrowth
      hf y.hasTemperateGrowth
  exact (ψ.hasTemperateGrowth hψ hψ1).comp
    ((t.hasTemperateGrowth.add
      (h B (ContinuousLinearMap.snd ℝ (C × X × Y) X).hasTemperateGrowth)).add
      (h (⅟(2 : R) • B) x.hasTemperateGrowth))

/-- Locally in the group variable, a single continuous linear operator turns any Schwartz
vector into its orbit as a joint Schwartz kernel. -/
private theorem exists_schroedingerSchwartz_kernel
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (z : C × X × Y) :
    ∃ K : 𝓢(X, ℂ) →L[ℂ] 𝓢((C × X × Y) × X, ℂ), ∀ᶠ w in 𝓝 z, ∀ φ,
      B.schroedingerSchwartz ψ ℂ hψ hψ1
        (fun y ↦ ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional.congr fun _ ↦ rfl)
        ⟨ofAdd w.1, ofAdd w.2⟩ φ =
        sliceRightCLM ℂ w (K φ) := by
  obtain ⟨χ, -, -, hχ⟩ := exists_hasCompactSupport_norm_le_one_eq_one_on_ball z 1
  let e := (ContinuousLinearEquiv.refl ℝ (C × X × Y)).skewProd
    (ContinuousLinearEquiv.refl ℝ X)
    (ContinuousLinearMap.fst ℝ X Y ∘L ContinuousLinearMap.snd ℝ C (X × Y))
  let phase := fun w : (C × X × Y) × X ↦
    ψ (w.1.1 + B w.2 w.1.2.2 + ⅟(2 : R) • B w.1.2.1 w.1.2.2)
  refine ⟨smulLeftCLM ℂ phase ∘L compCLMOfContinuousLinearEquiv ℂ e ∘L prodSMulCLM χ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  intro φ
  ext u
  simp [schroedinger_apply, phase, e, hχ w hw,
    smulLeftCLM_apply_apply (hasTemperateGrowth_schroedingerPhase B hψ hψ1), mul_comm]

/-- The archimedean Schwartz orbit is smooth after any continuous linear map to a complex
normed space. All three Heisenberg coordinates vary simultaneously. -/
theorem contDiff_apply_schroedingerSchwartz
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (T : 𝓢(X, ℂ) →L[ℂ] F) (φ : 𝓢(X, ℂ)) :
    ContDiff ℝ ∞ fun w : C × X × Y ↦
      T (B.schroedingerSchwartz ψ ℂ hψ hψ1
        (fun y ↦ ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional.congr fun _ ↦ rfl)
        ⟨ofAdd w.1, ofAdd w.2⟩ φ) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  obtain ⟨K, hK⟩ := B.exists_schroedingerSchwartz_kernel hψ hψ1 z
  exact ((K φ).contDiff_apply_sliceRightCLM T).contDiffAt.congr_of_eventuallyEq
    (hK.mono fun w hw ↦ congrArg T (hw φ))

/-- The mixed derivative of the Schwartz orbit at `z` in the directions `v`, as a continuous
linear operator on Schwartz space. Its evaluation is given by the ordinary derivative of
the translation and modulation formula. -/
def schroedingerSchwartzDeriv (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (z : C × X × Y) {n : ℕ} (v : Fin n → C × X × Y) : 𝓢(X, ℂ) →L[ℂ] 𝓢(X, ℂ) :=
  sliceRightCLM ℂ z ∘L iteratedLineDerivOpCLM ℂ _ (fun i ↦ (v i, (0 : X))) ∘L
    (B.exists_schroedingerSchwartz_kernel hψ hψ1 z).choose

/-- Taking mixed derivatives of the orbit commutes with testing by a continuous linear map. -/
theorem iteratedFDeriv_apply_schroedingerSchwartz
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (T : 𝓢(X, ℂ) →L[ℂ] F) (φ : 𝓢(X, ℂ)) (z : C × X × Y) {n : ℕ} (v : Fin n → C × X × Y) :
    iteratedFDeriv ℝ n (fun w : C × X × Y ↦
      T (B.schroedingerSchwartz ψ ℂ hψ hψ1
        (fun y ↦ ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional.congr fun _ ↦ rfl)
        ⟨ofAdd w.1, ofAdd w.2⟩ φ)) z v = T (B.schroedingerSchwartzDeriv hψ hψ1 z v φ) := by
  have hK := (B.exists_schroedingerSchwartz_kernel hψ hψ1 z).choose_spec
  have h := Filter.EventuallyEq.iteratedFDeriv ℝ
    (hK.mono fun w hw ↦ congrArg T (hw φ)) n
  rw [h.eq_of_nhds, iteratedFDeriv_apply_sliceRightCLM]
  simp [schroedingerSchwartzDeriv]

/-- Evaluation of an orbit derivative at a point of the configuration space. -/
@[simp]
theorem schroedingerSchwartzDeriv_apply (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (z : C × X × Y) {n : ℕ} (v : Fin n → C × X × Y) (φ : 𝓢(X, ℂ)) (u : X) :
    B.schroedingerSchwartzDeriv hψ hψ1 z v φ u =
      iteratedFDeriv ℝ n (fun w : C × X × Y ↦
        ψ (w.1 + B u w.2.2 + ⅟(2 : R) • B w.2.1 w.2.2) * φ (u + w.2.1)) z v := by
  simpa [schroedinger_apply] using
    (B.iteratedFDeriv_apply_schroedingerSchwartz hψ hψ1
      (BoundedContinuousFunction.evalCLM ℂ u ∘L toBoundedContinuousFunctionCLM ℂ X ℂ)
      φ z v).symm

/-- The order-zero orbit derivative is the original Schrödinger operator. -/
@[simp]
theorem schroedingerSchwartzDeriv_zero (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (z : C × X × Y) (v : Fin 0 → C × X × Y) :
    B.schroedingerSchwartzDeriv hψ hψ1 z v =
      B.schroedingerSchwartz ψ ℂ hψ hψ1
        (fun y ↦ ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional.congr fun _ ↦ rfl)
        ⟨ofAdd z.1, ofAdd z.2⟩ := by
  ext φ u
  simp [schroedinger_apply]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableAdd X]
  {μ : Measure X} [μ.IsAddRightInvariant] [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every Schwartz function has smooth orbit in the archimedean `Lᵖ` Schrödinger model.
For `p = 2` this is smoothness in the Hilbert norm. -/
theorem contDiff_schroedingerLp_toLp
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (φ : 𝓢(X, ℂ)) :
    ContDiff ℝ ∞ fun w : C × X × Y ↦
      B.schroedingerLp ψ ℂ μ p hψ1
        (fun y ↦ (hψ.comp (f := fun u ↦ B u y)
          ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional).aestronglyMeasurable)
        ⟨ofAdd w.1, ofAdd w.2⟩ (φ.toLp p μ) := by
  -- The real structures on complex Lᵖ obtained pointwise and by restriction agree.
  simpa only [toLpCLM_apply, toLp_schroedingerSchwartz] using!
    B.contDiff_apply_schroedingerSchwartz hψ hψ1 (toLpCLM ℂ ℂ p μ) φ

/-- The mixed norm derivatives in `Lᵖ` are the classes of the corresponding Schwartz
derivatives. In particular each such derivative depends continuously on the initial
Schwartz function in its Fréchet topology. -/
theorem iteratedFDeriv_schroedingerLp_toLp
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (φ : 𝓢(X, ℂ)) (z : C × X × Y) {n : ℕ} (v : Fin n → C × X × Y) :
    iteratedFDeriv ℝ n (fun w : C × X × Y ↦
      B.schroedingerLp ψ ℂ μ p hψ1
        (fun y ↦ (hψ.comp (f := fun u ↦ B u y)
          ((B.flip y).restrictScalars ℝ).continuous_of_finiteDimensional).aestronglyMeasurable)
        ⟨ofAdd w.1, ofAdd w.2⟩ (φ.toLp p μ)) z v =
      (B.schroedingerSchwartzDeriv hψ hψ1 z v φ).toLp p μ := by
  -- As above, the two real structures on Lᵖ agree.
  simpa only [toLpCLM_apply, toLp_schroedingerSchwartz] using!
    B.iteratedFDeriv_apply_schroedingerSchwartz hψ hψ1 (toLpCLM ℂ ℂ p μ) φ z v

end LinearMap
