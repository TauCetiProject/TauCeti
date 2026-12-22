/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Schwartz
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Comparing the Schwartz and Hilbert Schrödinger models

The inclusion of Schwartz functions into `Lᵖ` intertwines the Schrödinger actions constructed on
these spaces. For `p = 2` and additive Haar measure, this identifies the Schwartz model with a
dense invariant subspace of the Hilbert model. More generally, the inclusion is injective whenever
the measure is positive on nonempty open sets.

The comparison uses Mathlib's `SchwartzMap.toLpCLM`, `SchwartzMap.injective_toLp` and
`SchwartzMap.denseRange_toLpCLM`; no second inclusion or completion is constructed.
`LinearMap.schroedingerSchwartzToLp` bundles the inclusion as an intertwining map, with
`LinearMap.schroedingerSchwartzToLp_toLinearMap` identifying its underlying map with the existing
continuous linear inclusion. The comparison works for every exponent, while density requires a
finite exponent at least one.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§4.
* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, Lemma 2.2.
-/

public noncomputable section

open MeasureTheory SchwartzMap TauCeti
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section

variable {R X Y C V : Type*} [CommSemiring R] [Invertible (2 : R)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [TopologicalSpace C]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableAdd X]
  {B : X →ₗ[R] Y →ₗ[R] C} {ψ : AddChar C ℂ} {μ : Measure X}
  [μ.IsAddRightInvariant] [μ.HasTemperateGrowth] {p : ℝ≥0∞}

/-- Taking the `Lᵖ` class commutes with every Schwartz-space Schrödinger operator. In particular,
the Schwartz-to-`L²` inclusion intertwines the Schwartz and Hilbert models. -/
@[simp]
theorem toLp_schroedingerSchwartz (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (φ : 𝓢(X, V)) :
    (B.schroedingerSchwartz ψ V hψ hψ1 hB h φ).toLp p μ =
      B.schroedingerLp ψ V μ p hψ1
        (fun y ↦ (hψ.comp (hB y)).aestronglyMeasurable) h (φ.toLp p μ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [SchwartzMap.toLp_zero, map_zero]
  refine Lp.ext ?_
  filter_upwards [(B.schroedingerSchwartz ψ V hψ hψ1 hB h φ).coeFn_toLp hp μ,
    coeFn_schroedingerLp hψ1 (fun y ↦ (hψ.comp (hB y)).aestronglyMeasurable) h
      (φ.toLp p μ),
    schroedinger_congr_ae (ψ := ψ) h (φ.coeFn_toLp hp μ)] with u h₁ h₂ h₃
  rw [h₁, schroedingerSchwartz_apply, h₂, h₃]

variable [Fact (1 ≤ p)]

/-- The canonical inclusion of the Schwartz Schrödinger model into its `Lᵖ` model, as an
intertwining map. For `p = 2` and additive Haar measure, this is the inclusion of the dense
Schwartz subspace in the Hilbert model. -/
def schroedingerSchwartzToLp (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y) :
    Representation.IntertwiningMap (B.schroedingerSchwartz ψ V hψ hψ1 hB).toRepresentation
      (B.schroedingerLp ψ V μ p hψ1
        (fun y ↦ (hψ.comp (hB y)).aestronglyMeasurable)) where
  toLinearMap := (SchwartzMap.toLpCLM ℂ V p μ).toLinearMap
  isIntertwining' h := LinearMap.ext fun φ ↦ toLp_schroedingerSchwartz hψ hψ1 hB h φ

/-- The intertwining inclusion sends a Schwartz function to its existing `Lᵖ` class. -/
@[simp]
theorem schroedingerSchwartzToLp_apply (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y) (φ : 𝓢(X, V)) :
    schroedingerSchwartzToLp (V := V) (μ := μ) (p := p) hψ hψ1 hB φ = φ.toLp p μ :=
  (rfl)

/-- The underlying map of the intertwining inclusion is Mathlib's continuous linear inclusion. -/
@[simp]
theorem schroedingerSchwartzToLp_toLinearMap (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y) :
    (schroedingerSchwartzToLp (V := V) (μ := μ) (p := p) hψ hψ1 hB).toLinearMap =
      (SchwartzMap.toLpCLM ℂ V p μ).toLinearMap :=
  (rfl)

/-- The intertwining inclusion is injective for a measure positive on nonempty open sets. -/
theorem schroedingerSchwartzToLp_injective [μ.IsOpenPosMeasure]
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y) :
    Function.Injective (schroedingerSchwartzToLp (V := V) (μ := μ) (p := p) hψ hψ1 hB) := by
  intro φ χ h
  apply SchwartzMap.injective_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' μ
  simpa only [schroedingerSchwartzToLp_apply] using h

end

variable {R X Y C V : Type*} [CommSemiring R] [Invertible (2 : R)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [TopologicalSpace C]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace X] [BorelSpace X]
  {B : X →ₗ[R] Y →ₗ[R] C} {ψ : AddChar C ℂ} {μ : Measure X}
  [μ.IsAddRightInvariant] [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a finite exponent, the intertwining inclusion has dense range. In particular the
Hilbert Schrödinger model is the closure of its invariant Schwartz subspace. -/
theorem denseRange_schroedingerSchwartzToLp (hp : p ≠ ∞)
    (hψ : Continuous ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
    (hB : ∀ y, Continuous fun u ↦ B u y) :
    DenseRange (schroedingerSchwartzToLp (V := V) (μ := μ) (p := p) hψ hψ1 hB) := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  have he : (schroedingerSchwartzToLp (V := V) (μ := μ) (p := p) hψ hψ1 hB :
      𝓢(X, V) → Lp V p μ) = SchwartzMap.toLpCLM ℝ V p μ := by
    funext φ
    simp only [schroedingerSchwartzToLp_apply, SchwartzMap.toLpCLM_apply]
  rw [he]
  exact SchwartzMap.denseRange_toLpCLM hp

end LinearMap
