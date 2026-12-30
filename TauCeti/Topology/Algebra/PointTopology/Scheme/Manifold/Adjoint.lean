/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.TangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.Geometry.Lie.Adjoint.ContinuousAut

/-!
# The adjoint action of the Lie group of points

Let `K` be a complete nontrivially normed field, of any characteristic, and let `G = Spec H` be an
affine group scheme over `K`, smooth of relative dimension `n`. The group `G(K)` is an analytic Lie
group (`TauCeti.SchemePointTopology.instLieGroupPoints`), whose Lie algebra is the dual of the
cotangent space of `H` at the counit (`TauCeti.SchemePointTopology.groupLieAlgebraEquiv`). Under
this identification the adjoint action of the Lie group, defined by the derivative of conjugation,
is the algebraic adjoint action of `G`, defined by the action of conjugation on `H`. In particular
the two have the same determinant.

This turns statements about Lie groups that involve `det Ad`, such as the formula for the modular
character, into algebraic ones.

## Main results

* `TauCeti.SchemePointTopology.groupLieAlgebraEquiv_adjointContinuousLinearMap`: the adjoint action
  of the Lie group `G(K)` in terms of `H`.
* `TauCeti.SchemePointTopology.det_adjointContinuousLinearMap_affineContinuousMulEquiv`: its
  determinant is that of the algebraic adjoint action.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Lie
open scoped Manifold ContDiff TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K H : Type u} [NontriviallyNormedField K] [CompleteSpace K] [CommRing H]
  [HopfAlgebra K H] {n : ℕ}
  [SmoothOfRelativeDimension n ((Spec (.of H)).asOver (Spec (.of K))).hom]

/-- **The adjoint action of the Lie group of points** of a smooth affine group scheme `Spec H`: on
the dual of the cotangent space of `H` at the counit, `Ad(g)` is the differential of the
conjugation automorphism of `H`. -/
theorem groupLieAlgebraEquiv_adjointContinuousLinearMap (g : WithConv (H →ₐ[K] K))
    (v : GroupLieAlgebra 𝓘(K, Fin n → K)
      (Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom)) :
    groupLieAlgebraEquiv K n H
        (adjointContinuousLinearMap (I := 𝓘(K, Fin n → K)) (affineContinuousMulEquiv H g) v) =
      Derivation.dualCotangentMap (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
        (groupLieAlgebraEquiv K n H v) := by
  let φ := (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
  let G := (Spec (.of H)).asOver (Spec (.of K))
  let e := affineContinuousMulEquiv (k := K) (R := K) H
  -- By definition `hopfSpec` sends `H` to `G` (`TauCeti.hopfSpec_obj_eq_asOver`), so the
  -- endomorphism `f` of `G` given by conjugation by `g` typechecks.
  let f : G ⟶ G := ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ).op).hom.hom
  have : IsMonHom f := ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ).op).hom.isMonHom_hom
  have hf : f.left = Spec.map (CommRingCat.ofHom (φ : H →+* H)) := hopfSpec_map_hom_hom_left _
  have hconj : (ContinuousAut.conj (e g) : Points (R := K) G.hom →* Points (R := K) G.hom) =
      mapMonoidHom f := by
    ext1 y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : e g * e x * (e g)⁻¹ = e (BialgHom.mapDomain φ x) := by
      rw [HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, map_mul, map_mul, map_inv]
    rw [mapMonoidHom_apply, map_affineContinuousMulEquiv φ f hf, ← hx]
    exact ContinuousAut.conj_apply (e g) (e x)
  rw [← groupLieAlgebraEquiv_groupLieAlgebraMap (n := n) (m := n) φ f hf, ← hconj,
    groupLieAlgebraMap_continuousAutConj]

/-- **The determinant of the adjoint action of the Lie group of points** of a smooth affine group
scheme is that of the adjoint action on its algebraic Lie algebra. -/
theorem det_adjointContinuousLinearMap_affineContinuousMulEquiv (g : WithConv (H →ₐ[K] K)) :
    LinearMap.det (adjointContinuousLinearMap (I := 𝓘(K, Fin n → K))
        (affineContinuousMulEquiv (k := K) (R := K) H g)).toLinearMap =
      LinearMap.det (Derivation.adjointRepresentation K H K g) := by
  rw [← Derivation.det_dualCotangentMap_pointConjugationBialgEquiv,
    ← LinearMap.det_conj _ (groupLieAlgebraEquiv K n H)]
  congr 1
  ext1 y
  obtain ⟨v, rfl⟩ := (groupLieAlgebraEquiv K n H).surjective y
  simpa using groupLieAlgebraEquiv_adjointContinuousLinearMap g v

end TauCeti.SchemePointTopology
