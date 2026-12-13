/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Euler
public import TauCeti.RepresentationTheory.SU2.Rotations
public import TauCeti.RepresentationTheory.SU2.RotationTorus

/-!
# Euler angles for SO(3)

The Pauli double cover `TauCeti.SU2.toSO3` takes Edmonds's spin-one-half Euler element
to a product of rotations about the third, second and third axes. In fixed coordinates
all three angles acquire minus signs. The image of the north pole records this sign
convention for applications to spherical harmonics.

Every rotation has such a decomposition. Passing from SU(2) to SO(3) shortens the
range of the last angle from a full spinor period of `4π` to `2π`. We include the
endpoint `β = π` to cover rotations taking the north pole to the south pole.

See A. R. Edmonds, *Angular Momentum in Quantum Mechanics* (1957), §1.3 and
(4.1.9)–(4.1.13), and the earlier formalization in lean-SFVK, `SFVK/SU2/SO3.lean`.
-/

public section

open Matrix Real Set

namespace TauCeti
namespace SU2

/-- The diagonal spinor with phase `θ` rotates about the third axis by `-2θ`. -/
theorem coe_toSO3_torusExp (θ : ℝ) :
    (toSO3 (torusExp θ) : Matrix (Fin 3) (Fin 3) ℝ) = rotationZ (-(2 * θ)) := by
  rw [torusExp_def, toSO3_torusHom, sq, ← Circle.exp_add, ← two_mul, coe_rotationTorusHom]
  ext i j
  simp only [rotationZ_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg, neg_neg]

/-- The middle Euler factor rotates about the second axis by the negative middle angle. -/
theorem coe_toSO3_eulerMiddle (β : ℝ) :
    (toSO3 (eulerMiddle β) : Matrix (Fin 3) (Fin 3) ℝ) = rotationY (-β) := by
  refine ext_iff_mulVec.mpr fun x => ?_
  rw [coe_toSO3, pauliRotation_mulVec, Submonoid.coe_inclusion, coe_eulerMiddle]
  have hc := Real.cos_two_mul' (β / 2)
  have hs := Real.sin_two_mul (β / 2)
  rw [mul_div_cancel₀ β two_ne_zero] at hc hs
  simp only [pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, star_apply, pauli_apply]
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ring
  · linear_combination x 1 * Real.sin_sq_add_cos_sq (β / 2)
  · ring

/-- The Pauli image of the spinor Euler element in fixed coordinates. -/
theorem coe_toSO3_euler (α β γ : ℝ) :
    (toSO3 (euler α β γ) : Matrix (Fin 3) (Fin 3) ℝ) =
      rotationZ (-α) * rotationY (-β) * rotationZ (-γ) := by
  simp only [euler_def, map_mul, Submonoid.coe_mul, coe_toSO3_torusExp,
    coe_toSO3_eulerMiddle, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- The north pole has polar angle `β` and azimuth `π - α` after the Euler rotation
when `0 < β < π`. Its coordinates are independent of the last angle for all real angles. -/
theorem toSO3_euler_mulVec_single_two (α β γ : ℝ) :
    (toSO3 (euler α β γ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 =
      ![-sin β * cos α, sin β * sin α, cos β] := by
  rw [coe_toSO3_euler, mulVec_single_one]
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end SU2

/-- Every rotation admits a ZYZ Euler decomposition with both outer angles in
`[0, 2π)` and the middle angle in `[0, π]`, in the convention of `SU2.coe_toSO3_euler`. -/
theorem exists_eq_rotationZ_mul_rotationY_mul_rotationZ
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α β γ, α ∈ Ico 0 (2 * π) ∧ β ∈ Icc 0 π ∧ γ ∈ Ico 0 (2 * π) ∧
      (R : Matrix (Fin 3) (Fin 3) ℝ) = rotationZ (-α) * rotationY (-β) * rotationZ (-γ) := by
  obtain ⟨g, rfl⟩ := SU2.toSO3_surjective R
  obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := SU2.exists_euler_eq g
  rw [SU2.coe_toSO3_euler]
  rcases le_or_gt 0 γ with h | h
  · exact ⟨α, β, γ, hα, hβ, ⟨h, hγ.2⟩, rfl⟩
  refine ⟨α, β, γ + 2 * π, hα, hβ, ⟨by linarith [hγ.1], by linarith⟩, ?_⟩
  congr 1
  ext i j
  simp only [rotationZ_apply, cos_neg, sin_neg, cos_add_two_pi, sin_add_two_pi]

end TauCeti
