/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.CompleteBase.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# Power series over a field as a complete discrete valuation base

For a field `k` with the discrete topology, `k⟦X⟧` with the coefficientwise topology is the
equal-characteristic example of a complete discrete valuation base: the coefficientwise topology
is the `X`-adic one, `k⟦X⟧` is `X`-adically complete, and its residue field is `k`. So `k⟦X⟧` is a
base for residue characteristic `p` exactly when `k` is a perfect field of characteristic `p`.
No characteristic-zero hypothesis on the base is involved. Over the imperfect field `k(s)` of
rational functions in characteristic `p`, completeness and the residue characteristic hold but
the perfect residue condition fails.

## References

* P. Scholze, *Étale cohomology of diamonds*, §27, pp. 165–166.
-/

public section

open IsLocalRing PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

variable {p : ℕ} {k : Type*} [Field k] [TopologicalSpace k] [DiscreteTopology k]

/-- Power series over a discrete field are a complete discrete valuation base exactly when the
field is perfect of the given characteristic. -/
theorem isCompleteDVRBase_powerSeries_iff :
    IsCompleteDVRBase p k⟦X⟧ ↔ CharP k p ∧ PerfectField k := by
  have hk : IsAdic (maximalIdeal k) := by
    rw [maximalIdeal_eq_bot]
    exact is_bot_adic_iff.mpr inferInstance
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  rw [isCompleteDVRBase_iff, residueFieldOfPowerSeries.toRingHom.charP_iff
    residueFieldOfPowerSeries.injective p]
  refine ⟨fun ⟨_, _, hc, _⟩ ↦ ⟨hc, PerfectField.of_ringEquiv residueFieldOfPowerSeries⟩,
    fun ⟨hc, _⟩ ↦ ⟨WithPiTopology.isAdic_maximalIdeal hk, inferInstance, hc,
      PerfectField.of_ringEquiv residueFieldOfPowerSeries.symm⟩⟩

/-- Power series over a discrete perfect field of characteristic `p` are a complete discrete
valuation base for residue characteristic `p`. -/
theorem isCompleteDVRBase_powerSeries [CharP k p] [PerfectField k] : IsCompleteDVRBase p k⟦X⟧ :=
  isCompleteDVRBase_powerSeries_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Power series over the imperfect field `k(s)` of rational functions in characteristic `p` are
not a complete discrete valuation base: the residue field `k(s)` is not perfect. -/
theorem not_isCompleteDVRBase_powerSeries_ratFunc {F : Type*} [Field F] [Fact p.Prime]
    [CharP F p] [TopologicalSpace (RatFunc F)] [DiscreteTopology (RatFunc F)] :
    ¬ IsCompleteDVRBase p (RatFunc F)⟦X⟧ :=
  fun h ↦ not_perfectField_ratFunc F p (isCompleteDVRBase_powerSeries_iff.mp h).2

end TauCeti
