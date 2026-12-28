/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Haar
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Comparing Schrödinger models in dual coordinates

When the character of the half-pairing is the Euclidean Fourier kernel, normalized
Haar pullback carries the operators of `TauCeti.Fock.schroedingerRep` to the Schrödinger
operators for the given pairing. The comparison works for any additive Haar measure,
independently of the representation to be classified.
-/

public section

open Complex MeasureTheory TauCeti.Fock
open scoped InnerProductSpace

namespace LinearMap

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  {ι : Type*} [Fintype ι]
  (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (ψ : AddChar ℝ ℂ)
  (d : X ≃L[ℝ] EuclideanSpace ℝ ι) (r : Y ≃L[ℝ] EuclideanSpace ℝ ι)

variable (hr : ∀ x y, ψ (B x y / 2) = exp (-(I * (⟪d x, r y⟫_ℝ : ℂ))))

include hr in
private theorem phase_eq_sum (x : X) (y : Y) :
    ψ (B x y / 2) = exp (-(I * ∑ i, ((d x).ofLp i : ℂ) * (r y).ofLp i)) := by
  rw [hr, real_inner_comm]
  simp [PiLp.inner_apply, RCLike.inner_apply]

variable [DecidableEq ι] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

include hr in
/-- Dual coordinates identify the Euclidean Schrödinger model unitarily with the model
on `L²(X, μ)`, intertwining translation by `x` and modulation by the prescribed character. -/
theorem exists_schroedinger_coordinates :
    ∃ A : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ x y f, A (schroedingerRep 1 ((realLagrangian 1).equiv (d x, r y)) f) =ᵐ[μ] fun u ↦
        ψ (B u y + B x y / 2) * A f (u + x) := by
  have := d.toHomeomorph.secondCountableTopology
  have := d.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  obtain ⟨A, hA⟩ := d.toContinuousAddEquiv.exists_lpEquiv_of_isAddHaarMeasure
    (E := ℂ) μ volume 2 ℂ
  refine ⟨A, fun x y f ↦ ?_⟩
  have hq : QuasiMeasurePreserving d μ volume :=
    d.toContinuousAddEquiv.quasiMeasurePreserving_addHaar μ volume
  have hf := hq.ae (coeFn_schroedingerRep 1 (d x) (r y) f)
  filter_upwards [hA (schroedingerRep 1 ((realLagrangian 1).equiv (d x, r y)) f), hf,
    (measurePreserving_add_right μ x).quasiMeasurePreserving.ae (hA f)] with u h₁ h₂ h₃
  have hu : ψ (B u y) = exp (-(2 * I * ∑ i, ((d u).ofLp i : ℂ) * (r y).ofLp i)) := by
    rw [← add_halves (B u y), ψ.map_add_eq_mul, phase_eq_sum B ψ d r hr, ← Complex.exp_add]
    congr 1
    ring
  rw [h₁, h₃, ψ.map_add_eq_mul, hu, phase_eq_sum B ψ d r hr]
  simp [h₂, Complex.real_smul]
  ring

end LinearMap
