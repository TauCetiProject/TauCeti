/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Sphere.Point
public import TauCeti.RepresentationTheory.SU2.SO3
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares

/-!
# The orbit of the north pole under SU(2)

SU(2) acts on `ℝ³` through the double cover `TauCeti.SU2.toSO3`. The orbit of the north pole
`e₃ = (0, 0, 1)` under this action is the unit sphere `S²`, and the stabilizer of `e₃` is the
maximal torus `T`, so the orbit map identifies `SU(2)/T` with `S²`. In Euler angles the rotated
north pole `R(euler α β γ) e₃` has polar angle `β` and azimuth `π - α`.

## Main definitions

* `TauCeti.SU2.orbitPoint g`: the image `R(g) e₃` of the north pole.

## Main results

* `TauCeti.SU2.orbitPoint_eq_orbitPoint_iff`: `R(g) e₃ = R(h) e₃` exactly when `g⁻¹ h ∈ T`.
* `TauCeti.SU2.orbitPoint_euler`: `R(euler α β γ) e₃ = spherePoint β (π - α)`.
* `TauCeti.SU2.range_orbitPoint`: the orbit of the north pole is the unit sphere.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957, §1.3
  (Euler angles).
-/

public section

open Matrix
open scoped Real

namespace TauCeti
namespace SU2

/-- The image `R(g) e₃` of the north pole `e₃ = (0, 0, 1)` under the rotation `R(g) = toSO3 g`. -/
noncomputable def orbitPoint (g : SU2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1)

/-- The coordinates of `orbitPoint g` are the third column of the rotation `toSO3 g`. -/
theorem ofLp_orbitPoint (g : SU2) :
    WithLp.ofLp (orbitPoint g) = (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 := (rfl)

/-- The identity fixes the north pole. -/
@[simp]
theorem orbitPoint_one : orbitPoint 1 = EuclideanSpace.single 2 1 := by
  rw [orbitPoint, map_one, OneMemClass.coe_one, one_mulVec, PiLp.toLp_single]

/-- `orbitPoint` is equivariant: `R(gh) e₃ = R(g) (R(h) e₃)`. -/
theorem orbitPoint_mul (g h : SU2) :
    orbitPoint (g * h) =
      WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp (orbitPoint h)) := by
  rw [orbitPoint, ofLp_orbitPoint, map_mul, Submonoid.coe_mul, ← mulVec_mulVec]

/-- Two elements of SU(2) move the north pole to the same point exactly when they differ by an
element of the maximal torus on the right: the orbit of the north pole is `SU(2)/T`. -/
theorem orbitPoint_eq_orbitPoint_iff {g h : SU2} :
    orbitPoint g = orbitPoint h ↔ g⁻¹ * h ∈ torus := by
  have hT : (toSO3 (g⁻¹ * h) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 ↔
      orbitPoint (g⁻¹ * h) = orbitPoint 1 := by
    rw [orbitPoint, orbitPoint, map_one, OneMemClass.coe_one, one_mulVec]
    exact (WithLp.toLp_injective 2).eq_iff.symm
  rw [← toSO3_mulVec_single_two_eq_self_iff, hT]
  constructor
  · intro e
    rw [orbitPoint_mul, ← e, ← orbitPoint_mul, inv_mul_cancel]
  · intro e
    rw [← mul_inv_cancel_left g h, orbitPoint_mul, e, ← orbitPoint_mul, mul_one]

/-- The torus stabilizes the north pole: `R(gk) e₃ = R(g) e₃` for `k ∈ T`. -/
theorem orbitPoint_mul_of_mem_torus (g : SU2) {k : SU2} (hk : k ∈ torus) :
    orbitPoint (g * k) = orbitPoint g :=
  (orbitPoint_eq_orbitPoint_iff.mpr (by rwa [inv_mul_cancel_left])).symm

/-- **The orbit of the north pole in Euler angles**: `R(euler α β γ) e₃` has polar angle `β` and
azimuth `π - α`. -/
theorem orbitPoint_euler (α β γ : ℝ) : orbitPoint (euler α β γ) = spherePoint β (π - α) := by
  rw [orbitPoint, toSO3_euler_mulVec_single_two]
  ext i
  fin_cases i <;> simp

/-- The north pole moves on the unit sphere. -/
@[simp]
theorem norm_orbitPoint (g : SU2) : ‖orbitPoint g‖ = 1 := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [orbitPoint_euler, norm_spherePoint]

/-- **The orbit of the north pole is the unit sphere.** -/
theorem range_orbitPoint : Set.range orbitPoint = Metric.sphere 0 1 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun g ↦ by simp) fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hx
  have hdot : (Pi.single 2 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [show WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial], hx]
    simp
  obtain ⟨A, hA, hAx⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq (by simp) hdot
  obtain ⟨g, hg⟩ := toSO3_surjective ⟨A, hA⟩
  exact ⟨g, by rw [orbitPoint, hg, Subtype.coe_mk, hAx, WithLp.toLp_ofLp]⟩

end SU2

end TauCeti
