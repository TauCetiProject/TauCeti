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
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Power series over a field as a complete discrete valuation base

For a field `k` with the discrete topology, `k⟦X⟧` with the coefficientwise topology is the
equal-characteristic example of a complete discrete valuation base: the coefficientwise topology
is the `X`-adic one, `k⟦X⟧` is `X`-adically complete, and its residue field is `k`. So `k⟦X⟧` is a
base for residue characteristic `p` exactly when `k` is a perfect field of characteristic `p`.
No characteristic-zero hypothesis on the base is involved. For a prime `p`, power series over a
field `k(s)` of rational functions are never a base, whatever their topology: either the residue
field `k(s)` does not have characteristic `p`, or it does and is then imperfect.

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
@[simp]
theorem isCompleteDVRBase_powerSeries_iff :
    IsCompleteDVRBase p k⟦X⟧ ↔ CharP k p ∧ PerfectField k := by
  rw [isCompleteDVRBase_iff_of_irreducible (irreducible_X (R := k)),
    residueFieldOfPowerSeries.toRingHom.charP_iff residueFieldOfPowerSeries.injective p]
  refine ⟨fun ⟨_, _, hc, _⟩ ↦ ⟨hc, PerfectField.of_ringEquiv residueFieldOfPowerSeries⟩,
    fun ⟨hc, _⟩ ↦ ⟨WithPiTopology.isAdic_span_X, inferInstance, hc,
      PerfectField.of_ringEquiv residueFieldOfPowerSeries.symm⟩⟩

/-- Power series over a discrete perfect field of characteristic `p` are a complete discrete
valuation base for residue characteristic `p`. -/
theorem isCompleteDVRBase_powerSeries [CharP k p] [PerfectField k] : IsCompleteDVRBase p k⟦X⟧ :=
  isCompleteDVRBase_powerSeries_iff.mpr ⟨inferInstance, inferInstance⟩

/-- For a prime `p`, power series over a field `F(s)` of rational functions are not a complete
discrete valuation base for residue characteristic `p`, whatever their topology: the residue field
`F(s)` either does not have characteristic `p` or is imperfect. -/
theorem not_isCompleteDVRBase_powerSeries_ratFunc {F : Type*} [Field F] [Fact p.Prime]
    [TopologicalSpace (RatFunc F)⟦X⟧] : ¬ IsCompleteDVRBase p (RatFunc F)⟦X⟧ := fun h ↦ by
  have hc : CharP (RatFunc F) p := (residueFieldOfPowerSeries.toRingHom.charP_iff
    residueFieldOfPowerSeries.injective p).mp h.charP_residue
  have : CharP F p :=
    ((algebraMap F (RatFunc F)).charP_iff (algebraMap F (RatFunc F)).injective p).mpr hc
  have := h.perfect_residue
  exact not_perfectField_ratFunc F p (PerfectField.of_ringEquiv residueFieldOfPowerSeries)

end TauCeti
