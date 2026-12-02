/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Continuous derivations of power series

`PowerSeries.continuousDerivation_apply_eq_derivative_mul_apply_X` extends the
polynomial chain rule `Derivation.map_aeval` to power series by taking limits of
polynomial truncations in the coefficientwise topology.
-/

public section

open scoped PowerSeries.WithPiTopology Topology
open Filter

namespace PowerSeries

/-- A derivation `D` from `R⟦X⟧` with the coefficientwise topology to a Hausdorff module
satisfies `D f = d⁄dX f • D X` if `D` is continuous at `f` and the scalar action on
`D X` is continuous at `d⁄dX f`. -/
theorem continuousDerivation_apply_eq_derivative_mul_apply_X
    {R M : Type*} [CommSemiring R] [TopologicalSpace R]
    [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M] [TopologicalSpace M] [T2Space M]
    (f : R⟦X⟧) (D : Derivation R R⟦X⟧ M) (hD : ContinuousAt D f)
    (hsmul : ContinuousAt (fun a : R⟦X⟧ ↦ a • D X) (d⁄dX f)) :
    D f = d⁄dX f • D X := by
  have htrunc : Tendsto (fun n : ℕ ↦ (trunc (n + 1) f : R⟦X⟧)) atTop (𝓝 f) :=
    (WithPiTopology.tendsto_trunc_atTop R f).comp (tendsto_add_atTop_nat 1)
  have hleft : Tendsto (fun n : ℕ ↦ D (trunc (n + 1) f : R⟦X⟧)) atTop (𝓝 (D f)) :=
    hD.tendsto.comp htrunc
  have hright : Tendsto (fun n : ℕ ↦ (trunc n (d⁄dX f) : R⟦X⟧) • D X) atTop
      (𝓝 (d⁄dX f • D X)) :=
    hsmul.tendsto.comp (WithPiTopology.tendsto_trunc_atTop R (d⁄dX f))
  exact tendsto_nhds_unique_of_forall hleft hright fun n ↦ by
    rw [trunc_derivative]
    simpa only [Polynomial.aeval_def, algebraMap_eq, Polynomial.eval₂_C_X_eq_coe] using
      D.map_aeval (trunc (n + 1) f) X

end PowerSeries
