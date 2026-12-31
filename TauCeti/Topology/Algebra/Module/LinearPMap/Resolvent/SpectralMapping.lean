/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
public import Mathlib.Tactic.Module

/-!
# Spectral mapping for the resolvent of a partial linear map

At a resolvent point `z` of a partial linear map `A`, another scalar `w` is a
resolvent point precisely when `1 - (z - w) • A.resolvent z` is invertible.
This gives spectral mapping for the continuous operator `A.resolvent z`: for
a unit `u` over a commutative ring, `↑u` is outside its algebraic spectrum
exactly when `z - ↑u⁻¹` belongs to the resolvent set of `A`. Over a field, this
says that for `μ ≠ 0`, `μ` is outside the spectrum exactly when `z - μ⁻¹`
is a resolvent point.

The results use only a topological module with continuous addition and constant
scalar multiplication. In particular, they apply to bounded resolvents of
unbounded operators without a completeness or self-adjointness assumption.
The restriction `μ ≠ 0` is essential: zero can belong to the spectrum of the
resolvent of an unbounded operator.

## References

Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
Section IV.1 (spectral mapping for resolvents).
-/

public section

noncomputable section

namespace TauCeti.LinearPMap

open _root_.LinearPMap (IsResolventAt resolvent_subScalar subScalar subScalar_apply)

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {z w : 𝕜}

omit [IsTopologicalAddGroup X] in
/-- Adding the scalar operator `z - w` is the scalar shift by `w - z`. -/
private theorem _root_.LinearPMap.smul_one_vadd_eq_subScalar (A : X →ₗ.[𝕜] X) (z w : 𝕜) :
    ((((z - w) • 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) +ᵥ A) = subScalar A (w - z) := by
  refine _root_.LinearPMap.ext (by simp) fun x hx hy => ?_
  rw [LinearPMap.vadd_apply, subScalar_apply]
  simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self]
  module

/-- An invertible scalar perturbation of a resolvent gives the inverse at the
new spectral parameter, with no smallness assumption. -/
theorem isResolventAt_of_isUnit_one_sub_smul_resolvent (hz : z ∈ A.continuousResolventSet)
    (h : IsUnit (1 - (z - w) • A.resolvent z)) :
    IsResolventAt A w
      (A.resolvent z * Ring.inverse (1 - (z - w) • A.resolvent z)) := by
  rw [← smul_one_mul (z - w) (A.resolvent z)] at h ⊢
  have hp := ((z - w) • 1 : X →L[𝕜] X).isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent hz h
  rwa [LinearPMap.smul_one_vadd_eq_subScalar, isResolventAt_subScalar_iff, add_sub_cancel] at hp

/-- The exact invertibility criterion for changing a resolvent parameter. -/
theorem mem_continuousResolventSet_iff_isUnit_one_sub_smul_resolvent
    (hz : z ∈ A.continuousResolventSet) :
    w ∈ A.continuousResolventSet ↔ IsUnit (1 - (z - w) • A.resolvent z) := by
  rw [← smul_one_mul (z - w) (A.resolvent z),
    ← ContinuousLinearMap.mem_continuousResolventSet_vadd_iff_isUnit _ hz,
    LinearPMap.smul_one_vadd_eq_subScalar, mem_continuousResolventSet_subScalar_iff, add_sub_cancel]

/-- The resolvent at a new parameter `w` is obtained from that at a resolvent point `z` by inverting
the scalar perturbation, with no assumption on `w`: if the perturbation is not invertible, `w` is
not a resolvent point and both sides are `0`. -/
theorem resolvent_eq_mul_inverse_one_sub_smul_resolvent (hz : z ∈ A.continuousResolventSet)
    (w : 𝕜) :
    A.resolvent w = A.resolvent z * Ring.inverse (1 - (z - w) • A.resolvent z) := by
  rw [← smul_one_mul (z - w) (A.resolvent z), ← ContinuousLinearMap.resolvent_vadd _ hz,
    LinearPMap.smul_one_vadd_eq_subScalar, resolvent_subScalar, add_sub_cancel]

/-- The inverse of the scalar perturbation relating two resolvent parameters. -/
theorem inverse_one_sub_smul_resolvent (hz : z ∈ A.continuousResolventSet)
    (hw : w ∈ A.continuousResolventSet) :
    Ring.inverse (1 - (z - w) • A.resolvent z) = 1 + (z - w) • A.resolvent w := by
  have h := (mem_continuousResolventSet_iff_isUnit_one_sub_smul_resolvent hz).mp hw
  have hcancel := Ring.mul_inverse_cancel _ h
  rw [sub_mul, one_mul, smul_mul_assoc,
    ← resolvent_eq_mul_inverse_one_sub_smul_resolvent hz w] at hcancel
  exact sub_eq_iff_eq_add.mp hcancel

/-- **Resolvent spectral mapping** for a unit over a commutative ring: `↑u` lies
outside the spectrum of `R(z)` exactly when `z - ↑u⁻¹` is a resolvent point of `A`. -/
theorem notMem_spectrum_resolvent_iff_of_unit (hz : z ∈ A.continuousResolventSet) (u : 𝕜ˣ) :
    (u : 𝕜) ∉ spectrum 𝕜 (A.resolvent z) ↔ z - (↑u⁻¹ : 𝕜) ∈ A.continuousResolventSet := by
  rw [spectrum.notMem_iff,
    mem_continuousResolventSet_iff_isUnit_one_sub_smul_resolvent hz, sub_sub_cancel]
  simpa only [Units.smul_def, Algebra.algebraMap_eq_smul_one] using
    (IsUnit.smul_sub_iff_sub_inv_smul u (A.resolvent z))

end CommRing

section Field

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {z μ : 𝕜}

/-- **Resolvent spectral mapping**, away from zero: `μ` lies outside the spectrum
of `R(z)` exactly when `z - μ⁻¹` is a resolvent point of `A`. -/
theorem notMem_spectrum_resolvent_iff (hz : z ∈ A.continuousResolventSet) (hμ : μ ≠ 0) :
    μ ∉ spectrum 𝕜 (A.resolvent z) ↔ z - μ⁻¹ ∈ A.continuousResolventSet := by
  simpa only [Units.val_mk0, Units.val_inv_eq_inv_val] using
    notMem_spectrum_resolvent_iff_of_unit hz (Units.mk0 μ hμ)

end Field

end TauCeti.LinearPMap
