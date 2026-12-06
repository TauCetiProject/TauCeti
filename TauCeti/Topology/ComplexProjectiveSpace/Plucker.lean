/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Conjugation
public import TauCeti.Topology.ComplexProjectiveSpace.HermitianProjector

/-!
# The Plücker map of the planes of `ℂ³`

A plane `P` of `ℂ³` spanned by `u` and `v` has as Plücker coordinates the `2 × 2` minors of
`(u, v)`, the coordinates of `u ∧ v` in the basis `(e₁ ∧ e₂, e₂ ∧ e₀, e₀ ∧ e₁)` of `⋀² ℂ³`. They
are the coordinates of the cross product `u ×₃ v`, and a change of basis of `P` multiplies them by
its determinant. So the class of `u ×₃ v` in the projective plane `ℙ ℂ (Fin 3 → ℂ)` depends only on
`P`: it is the **Plücker point** of `P`
(`Euclidean.grassmannian.pluckerPoint`), defined here on the Grassmannian `G(ℂ³, 2)` of planes in
projection form (`Euclidean.grassmannian`), and it can be computed from any two linearly
independent vectors of `P` (`Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`).

The Plücker map is read through the Hermitian structure. The orthogonal complement of `P` is a
line spanned by a unit vector `x`, and `u ×₃ v` is a multiple of `conj x`: both are orthogonal to
`u` and `v` for the bilinear pairing `u ⬝ᵥ w = Σ uᵢ wᵢ`, since `conj x ⬝ᵥ u = ⟪x, u⟫_ℂ`. So the
Plücker point of `P` is `[conj x]`
(`Euclidean.grassmannian.pluckerPoint_eq_of_mem_orthogonal`), and the Plücker point of the plane
`L^⊥` orthogonal to a line `L` is the conjugate line `conj L`
(`Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`).
Consequently the Plücker map is a homeomorphism of `G(ℂ³, 2)` onto the projective plane
(`Euclidean.grassmannian.pluckerHomeomorph`): the composite of the passage `P ↦ P^⊥` to lines,
of the identification of lines with `CP²`, and of complex conjugation.

This is the form in which the Kirillov–Kostant–Souriau form of the coadjoint orbit of rank-two
projectors of `U(3)` is compared with the Fubini–Study form, in
`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Plucker`.

## Main definitions

* `Euclidean.grassmannian.pluckerPoint P`: the Plücker point of a plane `P` of `ℂ³`.
* `Euclidean.grassmannian.pluckerHomeomorph`: the Plücker map as a homeomorphism
  `G(ℂ³, 2) ≃ₜ ℙ ℂ (Fin 3 → ℂ)`.

## Main results

* `Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`: the Plücker point is the class of the
  cross product of any two linearly independent vectors of the plane.
* `Euclidean.grassmannian.pluckerPoint_eq_of_mem_orthogonal`: it is the conjugate of a unit
  normal of the plane.
* `Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`:
  the Plücker point of `L^⊥` is `conj L`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 5 (the Plücker embedding of Grassmannians).
-/

public section

noncomputable section

open Matrix Module Metric TauCeti TauCeti.ComplexProjectiveSpace
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Euclidean.grassmannian

/-- A basis of the plane of a point of `G(ℂ³, 2)`. -/
private def planeBasis (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) :
    Basis (Fin 2) ℂ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range :=
  finBasisOfFinrankEq ℂ _ (finrank_range P.property)

/-- The coordinates of the `i`-th vector of `planeBasis P`. -/
private def planeVector (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) (i : Fin 2) :
    Fin 3 → ℂ :=
  WithLp.ofLp (planeBasis P i : EuclideanSpace ℂ (Fin 3))

private theorem toLp_planeVector_mem (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    (i : Fin 2) :
    WithLp.toLp 2 (planeVector P i) ∈
      (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range :=
  (planeBasis P i).property

private theorem crossProduct_planeVector_ne_zero
    (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) :
    planeVector P 0 ⨯₃ planeVector P 1 ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent]
  have h := (planeBasis P).linearIndependent.map'
    ((WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).toLinearMap.comp
      (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range.subtype)
    (by simp [LinearMap.ker_comp, Submodule.ker_subtype])
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- The **Plücker point** of a plane `P` of `ℂ³`: the class in the projective plane
`ℙ ℂ (Fin 3 → ℂ)` of the cross product `u ×₃ v` of a basis `u, v` of `P`, whose coordinates are
the Plücker coordinates of `P`, the `2 × 2` minors of `(u, v)`, in the basis
`(e₁ ∧ e₂, e₂ ∧ e₀, e₀ ∧ e₁)` of `⋀² ℂ³`. It does not depend on the basis
(`Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`). -/
def pluckerPoint (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (planeVector P 0 ⨯₃ planeVector P 1)
    (crossProduct_planeVector_ne_zero P)

/-- **The Plücker point is the conjugate of a unit normal**: if the unit vector `x` is orthogonal
to the plane `P` of `ℂ³`, the Plücker point of `P` is `[conj x]`. -/
theorem pluckerPoint_eq_of_mem_orthogonal (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hx : (x : EuclideanSpace ℂ (Fin 3)) ∈
      (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).rangeᗮ) :
    pluckerPoint P = homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) :=
  mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk x _
    (Submodule.inner_left_of_mem_orthogonal (toLp_planeVector_mem P 0) hx)
    (Submodule.inner_left_of_mem_orthogonal (toLp_planeVector_mem P 1) hx)

/-- Every plane of `ℂ³` has a unit normal vector. -/
private theorem exists_mem_orthogonal (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) :
    ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1, (x : EuclideanSpace ℂ (Fin 3)) ∈
      (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).rangeᗮ := by
  have h : 2 + 1 = finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  obtain ⟨w, hw₀, hw, hQ⟩ := exists_norm_eq_one_eq_spanLine (grassmannianOrthogonalHomeomorph h P)
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
  rw [← range_coe_grassmannianOrthogonalHomeomorph h, hQ, range_coe_spanLine]
  exact Submodule.mem_span_singleton_self w

/-- **The Plücker point is computed by any basis**: for linearly independent vectors `u` and `v`
of the plane `P` of `ℂ³`, that is with `u ×₃ v ≠ 0`, the Plücker point of `P` is the class of the
cross product `u ×₃ v`, whose coordinates are the `2 × 2` minors of `(u, v)`. -/
theorem pluckerPoint_eq_mk_crossProduct (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    {u v : Fin 3 → ℂ}
    (hu : WithLp.toLp 2 u ∈ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range)
    (hv : WithLp.toLp 2 v ∈ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range)
    (huv : u ⨯₃ v ≠ 0) :
    pluckerPoint P = Projectivization.mk ℂ (u ⨯₃ v) huv := by
  obtain ⟨x, hx⟩ := exists_mem_orthogonal P
  rw [pluckerPoint_eq_of_mem_orthogonal P x hx,
    mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk x huv
      (Submodule.inner_left_of_mem_orthogonal hu hx) (Submodule.inner_left_of_mem_orthogonal hv hx)]

/-- **The Plücker point of the plane `L^⊥` is the conjugate line `conj L`**: for a point `L` of
`CP²`, the plane `L^⊥` of `ℂ³` orthogonal to it, the image of the projector `Π_L` under
`P ↦ 1 - P`, has Plücker point `conj L`, read in homogeneous coordinates. -/
@[simp]
theorem pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) (L : ComplexProjectiveSpace 2) :
    pluckerPoint (grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L)) =
      homeomorphProjectivization 2 (conjugation 2 L) := by
  induction L using ComplexProjectiveSpace.inductionOn with | h x => ?_
  refine pluckerPoint_eq_of_mem_orthogonal _ x ?_
  rw [range_coe_grassmannianOrthogonalHomeomorph, range_homeomorphGrassmannian_mk]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- **Read in `CP²`, the Plücker point of `L^⊥` is `conj L`**: through the homogeneous coordinates
`CP² ≃ₜ ℙ ℂ (Fin 3 → ℂ)`, the Plücker map of the plane orthogonal to a line `L` of `ℂ³` is complex
conjugation of `CP²`. -/
theorem homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) (L : ComplexProjectiveSpace 2) :
    (homeomorphProjectivization 2).symm
        (pluckerPoint (grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L))) =
      conjugation 2 L := by
  rw [pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian,
    Homeomorph.symm_apply_apply]

/-- **The Plücker map is a homeomorphism** `G(ℂ³, 2) ≃ₜ ℙ ℂ (Fin 3 → ℂ)` of the Grassmannian of
planes of `ℂ³` onto the projective plane: the composite of the passage `P ↦ P^⊥` to lines, of the
identification of lines with `CP²`, of complex conjugation and of homogeneous coordinates. Its
value at a plane is the Plücker point (`Euclidean.grassmannian.coe_pluckerHomeomorph`). -/
def pluckerHomeomorph : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2 ≃ₜ ℙ ℂ (Fin 3 → ℂ) :=
  ((grassmannianOrthogonalHomeomorph
      (by simp : 2 + 1 = finrank ℂ (EuclideanSpace ℂ (Fin 3)))).trans
    (homeomorphGrassmannian 2).symm).trans
    ((conjugationHomeomorph 2).trans (homeomorphProjectivization 2))

/-- The Plücker homeomorphism sends a plane to its Plücker point. -/
@[simp]
theorem coe_pluckerHomeomorph : ⇑pluckerHomeomorph = pluckerPoint := by
  funext P
  have h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  obtain ⟨L, rfl⟩ : ∃ L, grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L) = P :=
    ((homeomorphGrassmannian 2).trans (grassmannianOrthogonalHomeomorph h)).surjective P
  -- Passing twice to orthogonal complements is the identity, `1 - (1 - Q) = Q`.
  have hinv (h' : 2 + 1 = finrank ℂ (EuclideanSpace ℂ (Fin 3)))
      (Q : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 1) :
      grassmannianOrthogonalHomeomorph h' (grassmannianOrthogonalHomeomorph h Q) = Q :=
    Subtype.ext <| by simp only [coe_grassmannianOrthogonalHomeomorph, sub_sub_cancel]
  simp [pluckerHomeomorph, hinv,
    pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian]

/-- The Plücker point determines the plane. -/
theorem pluckerPoint_injective : Function.Injective pluckerPoint :=
  coe_pluckerHomeomorph ▸ pluckerHomeomorph.injective

/-- Every point of the projective plane is the Plücker point of a plane of `ℂ³`. -/
theorem pluckerPoint_surjective : Function.Surjective pluckerPoint :=
  coe_pluckerHomeomorph ▸ pluckerHomeomorph.surjective

/-- The Plücker map is continuous. -/
theorem continuous_pluckerPoint : Continuous pluckerPoint :=
  coe_pluckerHomeomorph ▸ pluckerHomeomorph.continuous

end Euclidean.grassmannian
