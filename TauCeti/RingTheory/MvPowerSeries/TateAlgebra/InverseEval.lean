/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Evaluation of Neumann inverses

A restricted series sufficiently close in Gauss norm to a constant multiplicative unit has
unit values on the closed polydisc when evaluated along a contractive coefficient homomorphism
into a complete ultrametric normed commutative ring. Its inverse values are given by evaluating
the Neumann series term by term. The coefficient ring need not be complete for these statements:
convergence takes place in the complete target ring. More generally, the normalized perturbation
bound suffices for any constant unit, without multiplicativity of its norm.

When the coefficient ring is complete as well, the series is a unit in the restricted algebra
itself, and evaluation carries its inverse to the inverse of its value. All inverses here are
`Ring.inverse`, so the statements also apply to targets which are not fields.

The argument uses the normalization and factorization of `TauCeti.IsNormMulUnit.of_norm_sub_lt`
and `TauCeti.IsNormMulUnit.hasSum_inverse_of_norm_sub_lt`, with the latter's geometric step shared
as `Units.hasSum_ringInverse_of_norm_inv_mul_sub_lt_one`.
`MvPowerSeries.hasSum_inverse_of_norm_sub_C_lt` is the source-algebra counterpart;
`MvPowerSeries.isNormMulUnit_of_norm_sub_C_lt` supplies the source unit for inverse preservation.
-/

public section

namespace RingHom

open MvPowerSeries TauCeti
open scoped Topology

variable {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {c : Fin k → ℝ} [∀ i, Fact (0 < c i)]
  (φ : R →+* S) (b : Fin k → S) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hb : ∀ i, ‖b i‖ ≤ c i)
  {u : Rˣ} {f : IsRestricted.subring (R := R) c}

private theorem norm_restrictedEval₂_normalized_sub_lt_one
    (hf : ‖algebraMap R _ ((u⁻¹ : Rˣ) : R) * (algebraMap R _ (u : R) - f)‖ < 1) :
    ‖φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)‖ < 1 := by
  simpa only [map_mul, map_sub, restrictedEval₂_algebraMap] using
    (norm_restrictedEval₂_le φ b hφ hb _).trans_lt hf

/-- A constant unit with normalized perturbation of Gauss norm less than one gives a unit
value along any contractive coefficient homomorphism into a complete ultrametric target. -/
theorem isUnit_restrictedEval₂_of_norm_inv_mul_sub_lt_one
    (hf : ‖algebraMap R _ ((u⁻¹ : Rˣ) : R) * (algebraMap R _ (u : R) - f)‖ < 1) :
    IsUnit (restrictedEval₂ φ b hφ hb f) := by
  have hz := norm_restrictedEval₂_normalized_sub_lt_one φ b hφ hb hf
  have h := NormedRing.isUnit_add_of_norm_inv_mul_lt_one (Units.map φ.toMonoidHom u)
    (D := restrictedEval₂ φ b hφ hb f - φ (u : R)) (by
      simp only [Units.coe_map_inv, toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
      rw [← neg_sub (φ (u : R)) (restrictedEval₂ φ b hφ hb f), mul_neg, norm_neg]
      exact hz)
  simpa using h

/-- The evaluated Neumann series about any constant unit converges to the inverse of the
value when the normalized perturbation has Gauss norm less than one. Only the target ring
needs to be complete. -/
theorem hasSum_inverse_restrictedEval₂_of_norm_inv_mul_sub_lt_one
    (hf : ‖algebraMap R _ ((u⁻¹ : Rˣ) : R) * (algebraMap R _ (u : R) - f)‖ < 1) :
    HasSum (fun n : ℕ ↦
      (φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)) ^ n *
        φ ((u⁻¹ : Rˣ) : R))
      (Ring.inverse (restrictedEval₂ φ b hφ hb f)) := by
  simpa only [Units.coe_map_inv, Units.coe_map, toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
    (Units.map φ.toMonoidHom u).hasSum_ringInverse_of_norm_inv_mul_sub_lt_one
      (f := restrictedEval₂ φ b hφ hb f)
      (by simpa only [Units.coe_map_inv, Units.coe_map, toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass] using
        norm_restrictedEval₂_normalized_sub_lt_one φ b hφ hb hf)

variable (hu : IsNormMulUnit (u : R))
  (hf : ‖f - ⟨C (u : R), isRestricted_C c _⟩‖ < ‖(u : R)‖)

include hu hf

private theorem norm_normalized_sub_lt_one :
    ‖algebraMap R _ ((u⁻¹ : Rˣ) : R) * (algebraMap R _ (u : R) - f)‖ < 1 := by
  let U := Units.map (algebraMap R (IsRestricted.subring (R := R) c)).toMonoidHom u
  have hU : IsNormMulUnit (U : IsRestricted.subring (R := R) c) :=
    hu.map _ norm_algebraMap_isRestrictedSubring
  exact hU.norm_units_inv_mul_lt
    (by simpa only [Units.coe_map, norm_sub_rev, algebraMap_isRestrictedSubring_eq_mk_C] using hf)
    (by simp [U])

/-- **Unit values on the closed polydisc.** A series within less than `‖u‖` of a constant
multiplicative unit `u` evaluates to a unit along any contractive coefficient homomorphism.
Only the target ring needs to be complete. -/
theorem isUnit_restrictedEval₂_of_norm_sub_C_lt :
    IsUnit (restrictedEval₂ φ b hφ hb f) :=
  isUnit_restrictedEval₂_of_norm_inv_mul_sub_lt_one φ b hφ hb (norm_normalized_sub_lt_one hu hf)

/-- **Evaluated Neumann series.** If the Gauss-norm distance to a constant multiplicative unit
`C u` is strictly less than `‖u‖`, its geometric expansion converges in the complete target to
the inverse of the evaluated series. No completeness of the coefficient ring or
multiplicativity of either ring's norm is required. -/
theorem hasSum_inverse_restrictedEval₂_of_norm_sub_C_lt :
    HasSum (fun n : ℕ ↦
      (φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)) ^ n *
        φ ((u⁻¹ : Rˣ) : R))
      (Ring.inverse (restrictedEval₂ φ b hφ hb f)) :=
  hasSum_inverse_restrictedEval₂_of_norm_inv_mul_sub_lt_one φ b hφ hb
    (norm_normalized_sub_lt_one hu hf)

/-- **Evaluation preserves the restricted inverse.** Under the Neumann hypothesis, over complete
coefficients, evaluating the inverse in the restricted algebra gives the inverse of the value. -/
theorem restrictedEval₂_ringInverse_of_norm_sub_C_lt [CompleteSpace R] :
    restrictedEval₂ φ b hφ hb (Ring.inverse f) =
      Ring.inverse (restrictedEval₂ φ b hφ hb f) :=
  (isNormMulUnit_of_norm_sub_C_lt hu hf).isUnit.map_ringInverse (restrictedEval₂ φ b hφ hb)

end RingHom
