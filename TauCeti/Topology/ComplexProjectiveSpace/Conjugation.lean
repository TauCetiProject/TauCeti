/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

/-!
# Complex conjugation of `CPⁿ`

Coordinatewise conjugation `x ↦ conj x` of `ℂⁿ⁺¹` preserves the unit sphere and carries complex
lines to complex lines, since `c x ↦ conj c • conj x`. So it descends to an involution of complex
projective space, **complex conjugation** `[x] ↦ [conj x]`
(`TauCeti.ComplexProjectiveSpace.conjugation`), which in homogeneous coordinates conjugates every
coordinate (`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`).

* **Dual hyperplanes and Plücker points.** For a unit vector `x`, the Hermitian orthogonal
  complement `x^⊥` is, in homogeneous coordinates, the hyperplane dual to the conjugate point
  `[conj x]` for the bilinear pairing `u ⬝ᵥ w = Σ uᵢ wᵢ`, since `conj x ⬝ᵥ u = ⟪x, u⟫_ℂ`
  (`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`).
  For a plane `x^⊥` of `ℂ³`, the cross product of two distinct points of it, whose coordinates
  are the Plücker coordinates of the plane, is `[conj x]`
  (`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`,
  `TauCeti.ComplexProjectiveSpace.mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk`).

A map of a Grassmannian built from the Hermitian structure can be antiholomorphic, and composing
with conjugation corrects this: the Plücker point of the plane `L^⊥` of `ℂ³` is the conjugate of
`L` (`Euclidean.grassmannian.pluckerPoint`, in `TauCeti.Topology.ComplexProjectiveSpace.Plucker`).
Conjugation is a homeomorphism (`TauCeti.ComplexProjectiveSpace.conjugationHomeomorph`); its
smoothness and its effect on the Fubini–Study form are in
`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.conjugation n`: complex conjugation `[x] ↦ [conj x]` of `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.conjugationHomeomorph n`: conjugation as a homeomorphism.

## Main results

* `TauCeti.ComplexProjectiveSpace.conjugation_mk`,
  `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`,
  `TauCeti.ComplexProjectiveSpace.conjugation_homeomorphProjectivization_symm_mk`: conjugation on
  the class of a unit vector and in homogeneous coordinates.
* `TauCeti.ComplexProjectiveSpace.conjugation_conjugation`: conjugation is an involution.
* `TauCeti.ComplexProjectiveSpace.conjugation_basePoint`: it fixes the base point `[e₀]`.
* `TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`: the
  hyperplane `x^⊥` is the hyperplane dual to `[conj x]`.
* `TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`,
  `TauCeti.ComplexProjectiveSpace.mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk`:
  the Plücker point of a plane `x^⊥` of `ℂ³` is `[conj x]`.
-/

public section

noncomputable section

open Function Metric
open scoped InnerProductSpace Matrix

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- **Complex conjugation of `CPⁿ`**, `[x] ↦ [conj x]`: the descent of coordinatewise conjugation
of the unit sphere `S²ⁿ⁺¹ ⊂ ℂⁿ⁺¹`, the conjugation of the standard orthonormal basis, which
carries unit multiples `c x` to unit multiples `conj c • conj x`. It is a smooth involution
(`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`,
`TauCeti.ComplexProjectiveSpace.conjugation_conjugation`) reversing the Fubini–Study form
(`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`). -/
def conjugation : ComplexProjectiveSpace n → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift n
    (fun x ↦ mk n ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩)
    fun c x ↦ (congrArg (mk n) (Subtype.ext (by
      simp only [Sphere.coe_sphere_smul, LinearIsometryEquiv.map_smulₛₗ]))).trans
      (mk_smul n ⟨starRingEnd ℂ c, by simp⟩ _)

/-- **Conjugation on the class of a unit vector** `x` is the class of the conjugate unit vector
`conj x`, the conjugation of `x` in the standard orthonormal basis. -/
@[simp]
theorem conjugation_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjugation n (mk n x) =
      mk n ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩ :=
  ComplexProjectiveSpace.lift_mk n _ _ x

/-- **Conjugation in homogeneous coordinates**: `[x₀ : ⋯ : xₙ] ↦ [conj x₀ : ⋯ : conj xₙ]`, read
through the homeomorphism `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem homeomorphProjectivization_conjugation_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    homeomorphProjectivization n (conjugation n (mk n x)) =
      Projectivization.mk ℂ (star (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))))
        (star_ne_zero.2 ((WithLp.ofLp_eq_zero _).not.2
          (ne_zero_of_mem_sphere one_ne_zero x))) := by
  rw [conjugation_mk, homeomorphProjectivization_mk]
  congr 1
  ext i
  rw [← EuclideanSpace.basisFun_inner, OrthonormalBasis.inner_conjugation,
    EuclideanSpace.basisFun_inner, starRingEnd_apply, Pi.star_apply]

/-- **Conjugation of a point in homogeneous coordinates**: the point `[v]` of `CPⁿ`, read through
the homeomorphism `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)`, goes to `[conj v]`. -/
@[simp]
theorem conjugation_homeomorphProjectivization_symm_mk (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    conjugation n ((homeomorphProjectivization n).symm (Projectivization.mk ℂ v hv)) =
      (homeomorphProjectivization n).symm
        (Projectivization.mk ℂ (star v) (star_ne_zero.2 hv)) := by
  rw [Homeomorph.eq_symm_apply, homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul,
    homeomorphProjectivization_conjugation_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨(‖WithLp.toLp 2 v‖⁻¹ : ℂ), by simp [star_smul]⟩

/-- **Conjugation is an involution** of `CPⁿ`. -/
@[simp]
theorem conjugation_conjugation (x : ComplexProjectiveSpace n) :
    conjugation n (conjugation n x) = x := by
  induction x using ComplexProjectiveSpace.inductionOn with | h x => ?_
  rw [conjugation_mk, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (OrthonormalBasis.conjugation_conjugation _ _))

/-- Conjugation of `CPⁿ` is involutive. -/
theorem conjugation_involutive : Involutive (conjugation n) :=
  conjugation_conjugation

/-- **Conjugation of `CPⁿ` is continuous**: it descends the continuous conjugation of the unit
sphere along the quotient map. -/
theorem continuous_conjugation : Continuous (conjugation n) := by
  refine (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 ?_
  rw [show conjugation n ∘ mk n = mk n ∘ fun x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩ from
    funext conjugation_mk]
  exact (continuous_mk n).comp
    (((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation.continuous.comp
      continuous_subtypeVal).subtype_mk _)

variable (n) in
/-- **Complex conjugation of `CPⁿ` as a homeomorphism**, its own inverse
(`TauCeti.ComplexProjectiveSpace.conjugationHomeomorph_symm`). -/
def conjugationHomeomorph : ComplexProjectiveSpace n ≃ₜ ComplexProjectiveSpace n where
  toEquiv := conjugation_involutive.toPerm _
  continuous_toFun := continuous_conjugation
  continuous_invFun := continuous_conjugation

@[simp]
theorem coe_conjugationHomeomorph : ⇑(conjugationHomeomorph n) = conjugation n :=
  (rfl)

@[simp]
theorem conjugationHomeomorph_symm : (conjugationHomeomorph n).symm = conjugationHomeomorph n :=
  (rfl)

/-- **Conjugation fixes the base point** `[e₀]`, whose coordinates are real. -/
@[simp]
theorem conjugation_basePoint : conjugation n (basePoint n) = basePoint n := by
  rw [basePoint_def, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (by
    simpa [EuclideanSpace.basisFun_apply] using
      OrthonormalBasis.conjugation_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) 0))

/-! ### The hyperplane dual to a conjugate point -/

/-- **The hyperplane `x^⊥` is dual to the conjugate point `[conj x]`.** A point `[u]` of the
projective space `ℙ ℂ (Fin (n + 1) → ℂ)` is orthogonal to `[conj x]` for the bilinear pairing
`u ⬝ᵥ w = Σ uᵢ wᵢ` exactly when `u` lies in the Hermitian orthogonal complement `x^⊥`, since
`conj x ⬝ᵥ u = ⟪x, u⟫_ℂ`. -/
theorem orthogonal_homeomorphProjectivization_conjugation_mk_iff
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) {u : Fin (n + 1) → ℂ} (hu : u ≠ 0) :
    (homeomorphProjectivization n (conjugation n (mk n x))).orthogonal
        (Projectivization.mk ℂ u hu) ↔
      ⟪(x : EuclideanSpace ℂ (Fin (n + 1))), WithLp.toLp 2 u⟫_ℂ = 0 := by
  rw [homeomorphProjectivization_conjugation_mk, Projectivization.orthogonal_mk,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]

/-- **The Plücker point of the plane `x^⊥` of `ℂ³` is the conjugate point `[conj x]`.** Let `[u]`
and `[v]` be two distinct points of the projective plane `ℙ ℂ (Fin 3 → ℂ)` lying in the plane
`x^⊥`, the Hermitian orthogonal complement of a unit vector `x`. The Plücker coordinates of the
plane they span are the coordinates of the cross product `u ×₃ v`, and its class, the point
`Projectivization.cross [u] [v]`, is `[conj x]`: the image of `[x]` under complex conjugation. -/
theorem cross_mk_eq_homeomorphProjectivization_conjugation_mk [DecidableEq ℂ]
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hux : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 u⟫_ℂ = 0)
    (hvx : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 v⟫_ℂ = 0)
    (huv : Projectivization.mk ℂ u hu ≠ Projectivization.mk ℂ v hv) :
    Projectivization.cross (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) =
      homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  -- Both `u ×₃ v` and `conj x` are orthogonal to `u` and `v` for the bilinear pairing, and the
  -- triple product expansion `(u ×₃ v) ×₃ conj x = (u ⬝ᵥ conj x) v - (v ⬝ᵥ conj x) u = 0`
  -- shows that they are proportional.
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp] at hux hvx
  rw [Projectivization.cross_mk_of_ne hu hv huv, homeomorphProjectivization_conjugation_mk,
    Projectivization.mk_eq_mk_iff_crossProduct_eq_zero, cross_cross_eq_smul_sub_smul, hux, hvx,
    zero_smul, zero_smul, sub_zero]

/-- **The cross product of two vectors of the plane `x^⊥` of `ℂ³` spans `conj x`.** Let `u` and
`v` be linearly independent vectors, that is with `u ×₃ v ≠ 0`, in the Hermitian orthogonal
complement `x^⊥` of a unit vector `x`. Then the line spanned by their cross product, whose
coordinates are the Plücker coordinates of the plane `x^⊥`, is `[conj x]`. -/
theorem mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) {u v : Fin 3 → ℂ} (huv : u ⨯₃ v ≠ 0)
    (hux : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 u⟫_ℂ = 0)
    (hvx : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 v⟫_ℂ = 0) :
    Projectivization.mk ℂ (u ⨯₃ v) huv = homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  classical
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at huv
  have hne : Projectivization.mk ℂ u hu ≠ Projectivization.mk ℂ v hv := by
    rwa [Ne, Projectivization.mk_eq_mk_iff_crossProduct_eq_zero]
  rw [← Projectivization.cross_mk_of_ne hu hv hne]
  exact cross_mk_eq_homeomorphProjectivization_conjugation_mk x hu hv hux hvx hne

end TauCeti.ComplexProjectiveSpace
