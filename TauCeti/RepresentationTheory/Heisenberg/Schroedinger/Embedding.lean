/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.LocallyConstant
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
public import Mathlib.RepresentationTheory.Intertwining

/-!
# The Schwartz–Bruhat inclusion into the Hilbert Schrödinger model

The canonical map from compactly supported locally constant functions to their `Lᵖ` classes
intertwines the Schrödinger actions. For `1 ≤ p < ∞` its image is dense when the underlying
space has a compact open basis and the measure is inner regular on sets of finite measure.
It is injective when every nonempty open set has positive measure.

Thus, for additive Haar measure on a nonarchimedean vector space and `p = 2`, this realizes
the smooth Schrödinger model as a dense invariant subspace of the Hilbert model. It does not
identify all smooth vectors of the latter.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§4.
-/

public noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

variable {R X Y C k : Type*} [CommSemiring R] [Invertible (2 : R)]
  [AddCommGroup X] [Module R X] [TopologicalSpace X] [ContinuousAdd X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [TopologicalSpace C]
  [NormedField k] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableAdd X]
  (B : X →ₗ[R] Y →ₗ[R] C) (ψ : AddChar C k) (V : Type*)
  [NormedAddCommGroup V] [NormedSpace k V]
  (hψ : IsLocallyConstant ψ) (hψ1 : ∀ c, ‖ψ c‖ = 1)
  (hB : ∀ y, Continuous fun u ↦ B u y)
  (μ : Measure X) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
  (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)

/-- The canonical inclusion of the Schwartz–Bruhat Schrödinger model into its `Lᵖ` realization,
as an equivariant linear map. -/
def schroedingerToLp : Representation.IntertwiningMap
    (B.schroedingerCompactlySupported ψ V hψ hB)
    (B.schroedingerLp ψ V μ p hψ1 hm) :=
  (LocallyConstant.compactlySupported.toLp p μ).intertwiningMap_of_isIntertwiningMap _ _
    fun h φ ↦ by
      apply Lp.ext
      refine (LocallyConstant.compactlySupported.coeFn_toLp p μ _).trans ?_
      rw [schroedingerCompactlySupported_apply]
      exact (B.schroedinger_congr_ae h
        (LocallyConstant.compactlySupported.coeFn_toLp p μ φ).symm).trans
          (coeFn_schroedingerLp hψ1 _ h _).symm

/-- The intertwiner is the canonical map taking a test function to its `Lᵖ` class. -/
@[simp]
theorem schroedingerToLp_toLinearMap :
    (B.schroedingerToLp ψ V hψ hψ1 hB μ p hm).toLinearMap =
      LocallyConstant.compactlySupported.toLp p μ := (rfl)

end LinearMap
