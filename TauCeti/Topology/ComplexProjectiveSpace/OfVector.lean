/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# The complex line of a vector

Complex projective space `CPⁿ` is modelled on unit vectors
(`TauCeti.ComplexProjectiveSpace.mk`). This file extends the projection to all vectors: the **ray
map** `TauCeti.ComplexProjectiveSpace.ofVector` sends a nonzero vector `v` of `ℂⁿ⁺¹` to the complex
line `[v / ‖v‖]` it spans, and `0` to the base point `[e₀]`.

The value at `0` is a convention. It makes the map total, so that it can be applied to a random
vector that is nonzero almost surely, such as a standard Gaussian vector.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.ofVector`: the ray map.

## Main results

* `TauCeti.ComplexProjectiveSpace.ofVector_coe`: on unit vectors the ray map is the projection.
* `TauCeti.ComplexProjectiveSpace.ofVector_smul`: nonzero multiples of a vector span the same line.
* `TauCeti.ComplexProjectiveSpace.ofVector_eq_ofVector_iff`: two nonzero vectors span the same line
  exactly when one is a complex multiple of the other.
* `TauCeti.ComplexProjectiveSpace.ofVector_toLinearIsometryEquiv`: the ray map is equivariant for
  the unitary group on nonzero vectors.
* `TauCeti.ComplexProjectiveSpace.continuousAt_ofVector`: the ray map is continuous away from the
  origin.
-/

public section

noncomputable section

open Matrix Metric

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- The **ray map**: a nonzero vector `v` is sent to the complex line `[v / ‖v‖]` it spans, and `0`
to the base point `[e₀]`. -/
def ofVector (v : EuclideanSpace ℂ (Fin (n + 1))) : ComplexProjectiveSpace n :=
  mk n (sphereDirection ⟨EuclideanSpace.single 0 1, by simp⟩ v)

/-- The ray map is the projection from the sphere after the direction map, with `e₀` as the
direction assigned to the origin. -/
theorem ofVector_eq_mk_sphereDirection (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ofVector n v = mk n (sphereDirection ⟨EuclideanSpace.single 0 1, by simp⟩ v) := by
  rw [ofVector]

/-- The ray map sends the origin to the base point. -/
@[simp]
theorem ofVector_zero : ofVector n 0 = basePoint n := by
  rw [ofVector, sphereDirection_zero, basePoint_def]

/-- On unit vectors the ray map is the projection from the sphere. -/
@[simp]
theorem ofVector_coe (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ofVector n x = mk n x := by
  rw [ofVector, sphereDirection_coe]

variable {n}

/-- A nonzero complex multiple of a unit vector `x` spans the line `[x]`: its direction is `x`
times the phase of the scalar. -/
private theorem ofVector_smul_coe {c : ℂ} (hc : c ≠ 0)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ofVector n (c • (x : EuclideanSpace ℂ (Fin (n + 1)))) = mk n x := by
  have hx : (x : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x
  rw [ofVector, mk_eq_mk_iff]
  -- The unit scalar relating the two representatives is the phase `c / ‖c‖`.
  refine ⟨⟨NormedSpace.normalize c, by simp [NormedSpace.norm_normalize hc]⟩, Subtype.ext ?_⟩
  rw [coe_sphereDirection_of_ne_zero _ (smul_ne_zero hc hx), Sphere.coe_sphere_smul]
  simp only [NormedSpace.normalize, norm_smul, norm_eq_of_mem_sphere x, mul_one]
  exact smul_assoc _ _ _

/-- **Nonzero multiples of a vector span the same line.** -/
@[simp]
theorem ofVector_smul {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ofVector n (c • v) = ofVector n v := by
  -- Write `v` as a positive real multiple of a unit vector.
  obtain rfl | ⟨r, hr, x, rfl⟩ := eq_zero_or_exists_eq_smul_coe_sphere v
  · rw [smul_zero]
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [← Complex.coe_smul, smul_smul, ofVector_smul_coe (mul_ne_zero hc hr'),
      ofVector_smul_coe hr']

/-- **Two nonzero vectors span the same line exactly when they are proportional.** Both hypotheses
are needed, since `ofVector n 0 = [e₀]` is a convention. -/
@[simp]
theorem ofVector_eq_ofVector_iff {v w : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) (hw : w ≠ 0) :
    ofVector n v = ofVector n w ↔ ∃ c : ℂ, c • w = v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- Write both vectors as positive multiples of unit vectors, which differ by a phase `u`.
    obtain ⟨r, hr, x, rfl⟩ := (eq_zero_or_exists_eq_smul_coe_sphere v).resolve_left hv
    obtain ⟨s, hs, y, rfl⟩ := (eq_zero_or_exists_eq_smul_coe_sphere w).resolve_left hw
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [← Complex.coe_smul, ← Complex.coe_smul, ofVector_smul_coe hr', ofVector_smul_coe hs',
      mk_eq_mk_iff] at h
    obtain ⟨u, rfl⟩ := h
    refine ⟨r * u * (s : ℂ)⁻¹, ?_⟩
    rw [← Complex.coe_smul, ← Complex.coe_smul, Sphere.coe_sphere_smul, smul_smul, smul_smul,
      inv_mul_cancel_right₀ hs']
  · rintro ⟨c, rfl⟩
    exact ofVector_smul (left_ne_zero_of_smul hv) w

/-- **The ray map is equivariant for the unitary group**: the line of `A v` is the image under `A`
of the line of `v`. The hypothesis `v ≠ 0` is needed, since `ofVector n 0 = [e₀]` is not fixed by
the unitary group when `n ≥ 1`. -/
theorem ofVector_toLinearIsometryEquiv (A : unitaryGroup (Fin (n + 1)) ℂ)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ofVector n (UnitaryGroup.toLinearIsometryEquiv A v) = A • ofVector n v := by
  obtain ⟨r, hr, x, rfl⟩ := (eq_zero_or_exists_eq_smul_coe_sphere v).resolve_left hv
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [← Complex.coe_smul, map_smul, ofVector_smul_coe hr', smul_mk,
    ← LinearIsometryEquiv.coe_smul_unitSphere, ofVector_smul_coe hr']

/-- The ray map is continuous away from the origin. -/
theorem continuousAt_ofVector {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ContinuousAt (ofVector n) v :=
  (continuous_mk n).continuousAt.comp (continuousAt_sphereDirection _ hv)

end TauCeti.ComplexProjectiveSpace
