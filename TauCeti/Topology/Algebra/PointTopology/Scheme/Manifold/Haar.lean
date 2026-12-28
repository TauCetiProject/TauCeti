/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Haar.LocalField
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.TangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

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

Local compactness of `G(K)`, which the scaling factor needs, is an instance argument of these
statements. It always holds, by
`TauCeti.SchemePointTopology.locallyCompactSpace_of_locallyOfFiniteType`, but Lean cannot infer it
from smoothness of relative dimension `n`, as `n` does not appear in the type of `G(K)`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3, for the analytic charts; the construction
  of the measure on pp. 192-196, Theorem 3.71, p. 196, and the calculation of the modulus of an
  automorphism on p. 197, for the Haar measure. The source assumes characteristic zero, which is not
  needed here.
-/

public section

open CategoryTheory AlgebraicGeometry MeasureTheory

open scoped ContDiff Manifold NNReal TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  {n : ℕ}

/-- **The Haar scaling factor of an automorphism of a smooth group scheme** `G` over a local field:
an endomorphism `g` of `G` that induces a homeomorphic automorphism `ψ` of `G(K)`, for instance an
automorphism of `G`, multiplies regular left Haar measures on `G(K)` by the normalized absolute
value of the determinant of its differential at the unit. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det_mapMonoidHom
    {G : Over (Spec (.of K))} [GrpObj G] [SmoothOfRelativeDimension n G.hom]
    [LocallyCompactSpace (Points (R := K) G.hom)] [MeasurableSpace (Points (R := K) G.hom)]
    [BorelSpace (Points (R := K) G.hom)] (g : G ⟶ G) [IsMonHom g]
    (ψ : Points (R := K) G.hom ≃ₜ* Points (R := K) G.hom)
    (hψ : ∀ x, ψ x = mapMonoidHom (R := K) g x) :
    mulEquivHaarChar ψ = (normalizedAbsoluteValue K (LinearMap.det
      ((mapMonoidHom (R := K) g).groupLieAlgebraMap 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) :
        GroupLieAlgebra 𝓘(K, Fin n → K) (Points (R := K) G.hom) →ₗ[K]
          GroupLieAlgebra 𝓘(K, Fin n → K) (Points (R := K) G.hom))) : ℝ≥0) := by
  rw [Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det (I := 𝓘(K, Fin n → K)) ψ
    ((contMDiff_mapMonoidHom g).congr hψ).contMDiffAt,
    show (ψ : Points (R := K) G.hom →* Points (R := K) G.hom) = mapMonoidHom g from
      MonoidHom.ext hψ]

/-- **The Haar scaling factor of an automorphism of a smooth affine group scheme** `Spec H` over a
local field: if the endomorphism `g` of `Spec H` is given by the endomorphism `φ` of the Hopf
algebra `H` and induces a homeomorphic automorphism `ψ` of the points, the scaling factor of `ψ` is
the normalized absolute value of the determinant of the endomorphism of the dual of the cotangent
space at the counit induced by `φ`. -/
theorem mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap
    {H : Type u} [CommRing H] [HopfAlgebra K H]
    [SmoothOfRelativeDimension n ((Spec (.of H)).asOver (Spec (.of K))).hom]
    [LocallyCompactSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    [MeasurableSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    [BorelSpace (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)]
    (φ : H →ₐc[K] H)
    (g : (Spec (.of H)).asOver (Spec (.of K)) ⟶ (Spec (.of H)).asOver (Spec (.of K)))
    [IsMonHom g] (hg : g.left = Spec.map (CommRingCat.ofHom (φ : H →+* H)))
    (ψ : Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom ≃ₜ*
      Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)
    (hψ : ∀ x, ψ x = mapMonoidHom (R := K) g x) :
    mulEquivHaarChar ψ =
      (normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ)) : ℝ≥0) := by
  -- `groupLieAlgebraEquiv` conjugates the differential of `g` to the dual cotangent map of `φ`
  have hconj : (groupLieAlgebraEquiv K n H).toLinearMap ∘ₗ
      ((mapMonoidHom (R := K) g).groupLieAlgebraMap 𝓘(K, Fin n → K) 𝓘(K, Fin n → K)).toLinearMap ∘ₗ
        (groupLieAlgebraEquiv K n H).symm.toLinearMap = Derivation.dualCotangentMap φ := by
    ext1 y
    obtain ⟨v, rfl⟩ := (groupLieAlgebraEquiv K n H).surjective y
    simpa using groupLieAlgebraEquiv_groupLieAlgebraMap φ g hg v
  rw [mulEquivHaarChar_eq_normalizedAbsoluteValue_det_mapMonoidHom (n := n) g ψ hψ,
    ← LinearMap.det_conj _ (groupLieAlgebraEquiv K n H), hconj]

end TauCeti.SchemePointTopology
