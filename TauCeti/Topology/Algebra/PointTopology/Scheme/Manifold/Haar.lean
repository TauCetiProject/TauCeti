/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Haar.LocalField
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.TangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Haar measure on the points of a smooth group scheme over a local field

Let `K` be a nonarchimedean local field of any characteristic and `G` a group scheme over `K`,
smooth of relative dimension `n`. The group `G(K)` is an analytic Lie group modelled on `Kⁿ`, so the
results of `TauCeti.Geometry.Lie.Haar.LocalField` apply to it. In particular its modular character
is `g ↦ |det Ad g|_K`
(`TauCeti.Lie.modularCharacter_eq_normalizedAbsoluteValue_det_adjoint 𝓘(K, Fin n → K)`).

This file computes the Haar scaling factor of an automorphism of the group scheme. It is the
normalized absolute value of the determinant of the differential at the unit
(`TauCeti.SchemePointTopology.mulEquivHaarChar_eq_normalizedAbsoluteValue_det_mapMonoidHom`). If
`G = Spec H` for a Hopf algebra `H`, it is the normalized absolute value of the determinant of the
endomorphism induced on the dual of the cotangent space of `H` at the counit
(`TauCeti.SchemePointTopology.mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap`),
which involves no analysis.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3.
-/

public section

open CategoryTheory AlgebraicGeometry MeasureTheory

open scoped ContDiff Manifold NNReal TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [IsUltrametricDist K] {n : ℕ}

/-- **The Haar scaling factor of an automorphism of a smooth group scheme** `G` over a local field:
on `G(K)` the automorphism `g` multiplies left Haar measures by the normalized absolute value of the
determinant of its differential at the unit. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det_mapMonoidHom
    {G : Over (Spec (.of K))} [GrpObj G] [SmoothOfRelativeDimension n G.hom]
    [LocallyCompactSpace (Points (R := K) G.hom)] [MeasurableSpace (Points (R := K) G.hom)]
    [BorelSpace (Points (R := K) G.hom)] (g : G ≅ G) [IsMonHom g.hom]
    (ψ : Points (R := K) G.hom ≃ₜ* Points (R := K) G.hom)
    (hψ : ∀ x, ψ x = mapMonoidHom (R := K) g.hom x) :
    mulEquivHaarChar ψ = (normalizedAbsoluteValue K (LinearMap.det
      ((mapMonoidHom (R := K) g.hom).groupLieAlgebraMap 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) :
        GroupLieAlgebra 𝓘(K, Fin n → K) (Points (R := K) G.hom) →ₗ[K]
          GroupLieAlgebra 𝓘(K, Fin n → K) (Points (R := K) G.hom))) : ℝ≥0) := by
  have hψ' (x) : ψ.symm x = mapMonoidHom (R := K) g.inv x := by
    rw [ContinuousMulEquiv.symm_apply_eq, hψ, ← MonoidHom.comp_apply, ← mapMonoidHom_comp]
    simp only [g.inv_hom_id, mapMonoidHom_id, MonoidHom.id_apply]
  rw [Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det (I := 𝓘(K, Fin n → K)) ψ
    ((contMDiff_mapMonoidHom g.hom).congr hψ).contMDiffAt
    ((contMDiff_mapMonoidHom g.inv).congr hψ').contMDiffAt,
    show (ψ : Points (R := K) G.hom →* Points (R := K) G.hom) = mapMonoidHom g.hom from
      MonoidHom.ext hψ]

/-- **The Haar scaling factor of an automorphism of a smooth affine group scheme** `Spec H` over a
local field: if the automorphism `g` is given by the endomorphism `φ` of the Hopf algebra `H`, it is
the normalized absolute value of the determinant of the endomorphism of the dual of the cotangent
space at the counit induced by `φ`. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap
    {H : Type u} [CommRing H] [HopfAlgebra K H]
    [SmoothOfRelativeDimension n ((Spec (.of H)).asOver (Spec (.of K))).hom]
    [LocallyCompactSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    [MeasurableSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    [BorelSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    (φ : H →ₐc[K] H)
    (g : (Spec (.of H)).asOver (Spec (.of K)) ≅ (Spec (.of H)).asOver (Spec (.of K)))
    [IsMonHom g.hom] (hg : g.hom.left = Spec.map (CommRingCat.ofHom (φ : H →+* H)))
    (ψ : Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom ≃ₜ*
      Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)
    (hψ : ∀ x, ψ x = mapMonoidHom (R := K) g.hom x) :
    mulEquivHaarChar ψ =
      (normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ)) : ℝ≥0) := by
  rw [mulEquivHaarChar_eq_normalizedAbsoluteValue_det_mapMonoidHom (n := n) g ψ hψ,
    ← LinearMap.det_conj _ (groupLieAlgebraEquiv K n H)]
  congr 4
  ext1 y
  obtain ⟨v, rfl⟩ := (groupLieAlgebraEquiv K n H).surjective y
  simpa using groupLieAlgebraEquiv_groupLieAlgebraMap φ g.hom hg v

end TauCeti.SchemePointTopology
