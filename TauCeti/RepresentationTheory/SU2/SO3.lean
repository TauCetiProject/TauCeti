/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sphere.SphericalCoordinates
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.Rotations
public import TauCeti.RepresentationTheory.SU2.RotationTorus

/-!
# Euler angles for SO(3)

The Pauli double cover `TauCeti.SU2.toSO3` takes Edmonds's spin-one-half Euler element
to a product of rotations about the third, second and third axes. In fixed coordinates
all three angles acquire minus signs. The image of the north pole records this sign
convention for applications to spherical harmonics. In spherical coordinates,
`TauCeti.SU2.orbitPoint_euler` gives `orbitPoint (euler α β γ) = spherePoint β (π - α)`.
By `TauCeti.SU2.range_orbitPoint`, the orbit of the north pole under `toSO3` is the entire
unit sphere, and by `TauCeti.SU2.orbitPoint_eq_orbitPoint_iff` two elements of SU(2) move the
north pole to the same point exactly when they differ by an element of the maximal torus `T` on
the right, so the orbit map identifies `SU(2)/T` with `S²`.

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
  rw [torusExp_def, toSO3_torusHom, rotationZ_def, neg_neg, two_mul, Circle.exp_add, sq]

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
    simp only [mulVec, dotProduct, Fin.sum_univ_three, rotationY_apply, cos_neg, sin_neg, hc, hs,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, cons_val, RCLike.star_def, Complex.conj_ofReal,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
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
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- The image `R(g) e₃` of the north pole under the rotation `toSO3 g`. -/
noncomputable def orbitPoint (g : SU2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1)

/-- Unfold `orbitPoint g` to the image of `e₃` under the matrix of `toSO3 g`. -/
theorem orbitPoint_def (g : SU2) :
    orbitPoint g = WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) :=
  (rfl)

/-- The orbit of the north pole is equivariant: `R(gh) e₃ = R(g) (R(h) e₃)`. -/
theorem orbitPoint_mul (g h : SU2) :
    orbitPoint (g * h) =
      WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (orbitPoint h).ofLp) := by
  rw [orbitPoint_def, orbitPoint_def, map_mul, Submonoid.coe_mul, ← mulVec_mulVec]

/-- The identity fixes the north pole. -/
@[simp] theorem orbitPoint_one : orbitPoint 1 = WithLp.toLp 2 (Pi.single 2 1) := by
  rw [orbitPoint_def, map_one, Submonoid.coe_one, one_mulVec]

/-- Right multiplication by the diagonal torus preserves the image of the north pole. -/
theorem orbitPoint_mul_of_mem_torus (g : SU2) {t : SU2} (ht : t ∈ torus) :
    orbitPoint (g * t) = orbitPoint g := by
  rw [orbitPoint_mul, orbitPoint_def t, toSO3_mulVec_single_two_eq_self_iff.mpr ht, orbitPoint_def]

/-- Two elements of SU(2) move the north pole to the same point exactly when they differ by an
element of the maximal torus on the right: the orbit of the north pole is `SU(2)/T`. -/
theorem orbitPoint_eq_orbitPoint_iff {g h : SU2} :
    orbitPoint g = orbitPoint h ↔ g⁻¹ * h ∈ torus := by
  refine ⟨fun e ↦ ?_, fun ht ↦ ?_⟩
  · have h1 : orbitPoint (g⁻¹ * h) = orbitPoint 1 := by
      rw [orbitPoint_mul, ← e, ← orbitPoint_mul, inv_mul_cancel]
    rw [orbitPoint_one, orbitPoint_def] at h1
    exact toSO3_mulVec_single_two_eq_self_iff.mp (WithLp.toLp_injective 2 h1)
  · rw [← orbitPoint_mul_of_mem_torus g ht, mul_inv_cancel_left]

/-- Right multiplication by a torus exponential preserves the image of the north pole. -/
@[simp] theorem orbitPoint_mul_torusExp (g : SU2) (t : ℝ) :
    orbitPoint (g * torusExp t) = orbitPoint g :=
  orbitPoint_mul_of_mem_torus g (torusExp_mem_torus t)

/-- **The Euler rotation of the north pole** has polar angle `β` and azimuth `π - α`. -/
@[simp]
theorem orbitPoint_euler (α β γ : ℝ) : orbitPoint (euler α β γ) = spherePoint β (π - α) := by
  rw [orbitPoint_def, toSO3_euler_mulVec_single_two, spherePoint_def, Real.cos_pi_sub,
    Real.sin_pi_sub, mul_neg, neg_mul]

/-- `orbitPoint g` is a unit vector. -/
@[simp]
theorem norm_orbitPoint (g : SU2) : ‖orbitPoint g‖ = 1 := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [orbitPoint_euler, norm_spherePoint]

/-- **`SU(2)` acts transitively on the unit sphere:** every unit vector of `ℝ³` is the image of the
north pole under some `toSO3 g`. -/
theorem exists_orbitPoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃ g : SU2, orbitPoint g = x := by
  obtain ⟨θ, -, φ, rfl⟩ := exists_spherePoint_eq hx
  exact ⟨euler (π - φ) θ 0, by rw [orbitPoint_euler, sub_sub_cancel]⟩

/-- **The orbit of the north pole is the unit sphere.** -/
theorem range_orbitPoint : Set.range orbitPoint = Metric.sphere 0 1 :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr fun g ↦ by simp) fun _ hx ↦
    exists_orbitPoint_eq (mem_sphere_zero_iff_norm.mp hx)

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
  rw [neg_add, ← sub_eq_add_neg, rotationZ_sub_two_pi]

end TauCeti
