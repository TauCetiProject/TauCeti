/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units

/-!
# Evaluation of Neumann inverses

A restricted series sufficiently close in Gauss norm to a constant multiplicative unit has
unit values throughout its closed polydisc. Its inverse values are given by evaluating the
Neumann series term by term. The coefficient ring need not be complete for these statements:
convergence takes place in the complete target ring.

When the coefficient ring is complete as well, the series is a unit in the restricted algebra
itself, and evaluation carries its inverse to the inverse of its value. All inverses here are
`Ring.inverse`, so the statements also apply to targets which are not fields.

The construction uses the Neumann inverse criterion of
`MvPowerSeries.isNormMulUnit_of_norm_sub_C_lt` and the geometric series theorem
`hasSum_geom_series_inverse`.
-/

public section

namespace RingHom

open MvPowerSeries TauCeti
open scoped Topology

variable {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {c : Fin k → ℝ} [∀ i, Fact (0 < c i)]
  (φ : R →+* S) (b : Fin k → S) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hb : ∀ i, ‖b i‖ ≤ c i)
  {u : Rˣ} (hu : IsNormMulUnit (u : R)) {f : IsRestricted.subring (R := R) c}
  (hf : ‖f - ⟨C (u : R), isRestricted_C c _⟩‖ < ‖(u : R)‖)

include hu hf

private theorem norm_restrictedEval₂_normalized_sub_lt_one :
    ‖φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)‖ < 1 := by
  have : Nontrivial R := nontrivial_of_ne (u : R) 0
    (norm_pos_iff.mp ((norm_nonneg _).trans_lt hf))
  have : NormOneClass R := ⟨hu.norm_one⟩
  let v : IsRestricted.subring (R := R) c := ⟨C ((u⁻¹ : Rˣ) : R), isRestricted_C c _⟩
  let a : IsRestricted.subring (R := R) c := ⟨C (u : R), isRestricted_C c _⟩
  have hv : IsNormMulUnit v := isNormMulUnit_C hu.units_inv
  have heq : restrictedEval₂ φ b hφ hb (v * (a - f)) =
      φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f) := by
    rw [map_mul, map_sub]
    simp [v, a, restrictedEval₂_apply, Huber.weightedEval_C]
  rw [← heq]
  refine (norm_restrictedEval₂_le φ b hφ hb _).trans_lt ?_
  rw [hv.norm_mul, norm_C, (Units.isNormMulUnit_iff_norm_inv u).mp hu,
    inv_mul_lt_one₀ ((norm_nonneg _).trans_lt hf)]
  simpa only [norm_sub_rev] using hf

/-- **Unit values on the closed polydisc.** A series within less than `‖u‖` of a constant
multiplicative unit `u` evaluates to a unit along any contractive coefficient homomorphism.
Only the target ring needs to be complete. -/
theorem isUnit_restrictedEval₂_of_norm_sub_C_lt :
    IsUnit (restrictedEval₂ φ b hφ hb f) := by
  let z := φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)
  have hz : ‖z‖ < 1 := norm_restrictedEval₂_normalized_sub_lt_one φ b hφ hb hu hf
  have hfactor : restrictedEval₂ φ b hφ hb f = φ (u : R) * (1 - z) := by
    dsimp [z]
    have hi : φ (u : R) * φ ((u⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
    linear_combination (φ (u : R) - restrictedEval₂ φ b hφ hb f) * hi
  rw [hfactor]
  exact (u.isUnit.map φ).mul (isUnit_one_sub_of_norm_lt_one hz)

/-- **Evaluated Neumann series.** The geometric expansion about a constant multiplicative unit
converges to the inverse of the evaluated series. No completeness of the coefficient ring or
multiplicativity of either ring's norm is required. -/
theorem hasSum_inverse_restrictedEval₂_of_norm_sub_C_lt :
    HasSum (fun n : ℕ ↦
      (φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)) ^ n *
        φ ((u⁻¹ : Rˣ) : R))
      (Ring.inverse (restrictedEval₂ φ b hφ hb f)) := by
  let z := φ ((u⁻¹ : Rˣ) : R) * (φ (u : R) - restrictedEval₂ φ b hφ hb f)
  have hz : ‖z‖ < 1 := norm_restrictedEval₂_normalized_sub_lt_one φ b hφ hb hu hf
  have hfactor : restrictedEval₂ φ b hφ hb f = φ (u : R) * (1 - z) := by
    dsimp [z]
    have hi : φ (u : R) * φ ((u⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul]; simp
    linear_combination (φ (u : R) - restrictedEval₂ φ b hφ hb f) * hi
  have hinv : Ring.inverse (restrictedEval₂ φ b hφ hb f) =
      Ring.inverse (1 - z) * φ ((u⁻¹ : Rˣ) : R) := by
    rw [hfactor, Ring.inverse_mul (.inl (u.isUnit.map φ)),
      ← u.isUnit.map_ringInverse φ, Ring.inverse_unit]
  rw [hinv]
  exact (hasSum_geom_series_inverse z hz).mul_right _

/-- **Evaluation preserves the restricted inverse.** Under the Neumann hypothesis, over complete
coefficients, evaluating the inverse in the restricted algebra gives the inverse of the value. -/
theorem restrictedEval₂_inverse_of_norm_sub_C_lt [CompleteSpace R] :
    restrictedEval₂ φ b hφ hb (Ring.inverse f) =
      Ring.inverse (restrictedEval₂ φ b hφ hb f) :=
  (isNormMulUnit_of_norm_sub_C_lt hu hf).isUnit.map_ringInverse (restrictedEval₂ φ b hφ hb)

end RingHom
