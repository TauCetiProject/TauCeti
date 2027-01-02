/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization.Unitary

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
* `TauCeti.ComplexProjectiveSpace.ofVector_eq_homeomorphProjectivization_symm_mk`: on nonzero
  vectors the ray map is the projection to the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`, read in
  `CPⁿ`.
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

/-- **On nonzero vectors the ray map is the projection to the projectivization**: under the
identification `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)`, the point `ofVector n v` is the line `[v]`. -/
theorem ofVector_eq_homeomorphProjectivization_symm_mk {v : EuclideanSpace ℂ (Fin (n + 1))}
    (hv : v ≠ 0) :
    ofVector n v = (homeomorphProjectivization n).symm
      (Projectivization.mk ℂ (WithLp.ofLp v) ((WithLp.ofLp_eq_zero 2).not.2 hv)) := by
  rw [homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul, ofVector]
  -- Both sides are the class of the unit vector `v / ‖v‖`, scaled over `ℝ` and over `ℂ`.
  refine congrArg (mk n) (Subtype.ext ?_)
  simp only [coe_sphereDirection_of_ne_zero _ hv, NormedSpace.normalize, WithLp.toLp_ofLp,
    ← Complex.ofReal_inv, Complex.coe_smul]

/-- **Two nonzero vectors span the same line exactly when they are proportional.** Both hypotheses
are needed, since `ofVector n 0 = [e₀]` is a convention. -/
@[simp]
theorem ofVector_eq_ofVector_iff {v w : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) (hw : w ≠ 0) :
    ofVector n v = ofVector n w ↔ ∃ c : ℂ, c • w = v := by
  rw [ofVector_eq_homeomorphProjectivization_symm_mk hv,
    ofVector_eq_homeomorphProjectivization_symm_mk hw, EmbeddingLike.apply_eq_iff_eq,
    Projectivization.mk_eq_mk_iff']
  exact exists_congr fun c ↦ by rw [← WithLp.ofLp_smul, (WithLp.ofLp_injective 2).eq_iff]

/-- **Nonzero multiples of a vector span the same line.** -/
@[simp]
theorem ofVector_smul {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ofVector n (c • v) = ofVector n v := by
  obtain rfl | hv := eq_or_ne v 0
  · rw [smul_zero]
  · exact (ofVector_eq_ofVector_iff (smul_ne_zero hc hv) hv).2 ⟨c, rfl⟩

/-- **The ray map is equivariant for the unitary group**: the line of `A v` is the image under `A`
of the line of `v`. The hypothesis `v ≠ 0` is needed, since `ofVector n 0 = [e₀]` is not fixed by
the unitary group when `n ≥ 1`. -/
theorem ofVector_toLinearIsometryEquiv (A : unitaryGroup (Fin (n + 1)) ℂ)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ofVector n (UnitaryGroup.toLinearIsometryEquiv A v) = A • ofVector n v := by
  have hAv : UnitaryGroup.toLinearIsometryEquiv A v ≠ 0 :=
    (UnitaryGroup.toLinearIsometryEquiv A).map_ne_zero_iff.2 hv
  rw [ofVector_eq_homeomorphProjectivization_symm_mk hAv,
    ofVector_eq_homeomorphProjectivization_symm_mk hv, ← homeomorphProjectivization_symm_toGL_smul,
    Projectivization.smul_mk]
  simp only [UnitaryGroup.toGL_smul, UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The ray map is continuous away from the origin. -/
theorem continuousAt_ofVector {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ContinuousAt (ofVector n) v :=
  (continuous_mk n).continuousAt.comp (continuousAt_sphereDirection _ hv)

end TauCeti.ComplexProjectiveSpace
