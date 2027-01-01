/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Manifold
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.TangentSpace

/-!
# The Lie algebra of the analytic group of points of a smooth affine group

Let `K` be a complete nontrivially normed field and `G = Spec H` a smooth affine group over `K`. The
Lie algebra of the analytic Lie group `G(K) = WithConv (H →ₐ[K] K)` is the dual of the cotangent
space of `G` at the identity: a tangent vector `v` sends the class of `h ∈ H` to the derivative of
the function `x ↦ x h` in the direction `v`. Under this identification the differential of the map
of points given by a homomorphism `φ` of Hopf algebras is the dual of the cotangent map of `φ`.

`TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.TangentSpace` has the same results for the
points of a group scheme that is smooth of a given relative dimension. Here the points are algebra
homomorphisms and no dimension is given.

## Main definitions

* `TauCeti.PointTopology.groupLieAlgebraEquiv`: the Lie algebra of `G(K)` is the dual of the
  cotangent space of `G` at the identity.

## Main results

* `TauCeti.PointTopology.groupLieAlgebraEquiv_cotangentMap`: its formula on the class of `h`.
* `TauCeti.PointTopology.groupLieAlgebraEquiv_groupLieAlgebraMap`: the differential of a
  homomorphism of points.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
-/

public section

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {K H H' : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H]
  [CommRing H'] [HopfAlgebra K H'] [Algebra.Smooth K H']

omit [CompleteSpace K] [Algebra.Smooth K H] in
/-- The identity of `G(K)` is the counit. -/
private theorem toConv_counitAlgHom :
    WithConv.toConv (_root_.Bialgebra.counitAlgHom K H) = (1 : WithConv (H →ₐ[K] K)) :=
  WithConv.ext (AlgHom.ext fun h ↦ by simp)

variable (K H) in
/-- **The Lie algebra of the analytic group of points of a smooth affine group** `Spec H` is the
dual of the cotangent space of `H` at the counit. The functional of a tangent vector `v` sends the
class of `h` to the derivative of `x ↦ x h` in the direction `v`
(`TauCeti.PointTopology.groupLieAlgebraEquiv_cotangentMap`). -/
noncomputable def groupLieAlgebraEquiv :
    GroupLieAlgebra 𝓘(K, ModelSpace K H K) (WithConv (H →ₐ[K] K)) ≃ₗ[K]
      Module.Dual K (Bialgebra.CotangentSpace K H) :=
  -- the Lie algebra is the model space by definition, read in the preferred chart at `1`
  (mem_atlas_withConv_iff.1 (chart_mem_atlas (ModelSpace K H K)
    (1 : WithConv (H →ₐ[K] K)))).tangentEquiv (x := _root_.Bialgebra.counitAlgHom K H) (by
      simp [toConv_counitAlgHom])

/-- The functional of a tangent vector `v` at the identity sends the cotangent class of `h` to the
derivative of the function `x ↦ x h` in the direction `v`. -/
@[simp]
theorem groupLieAlgebraEquiv_cotangentMap
    (v : GroupLieAlgebra 𝓘(K, ModelSpace K H K) (WithConv (H →ₐ[K] K))) (h : H) :
    groupLieAlgebraEquiv K H v (Bialgebra.cotangentMap K H h) =
      mvfderiv 𝓘(K, ModelSpace K H K) (fun x : WithConv (H →ₐ[K] K) ↦ x.ofConv h) 1 v := by
  have hd := (contMDiff_ofConv_apply (k := K) (K := K) (r := ω) K h).mdifferentiable (by simp) 1
  rw [hd.mvfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  refine (IsAnalyticChart.tangentEquiv_cotangentMap (E := ModelSpace K H K) _ _ v h).trans ?_
  -- the Lie algebra is the model space `ModelSpace K H K` by definition
  refine congrArg (fun D : ModelSpace K H K →L[K] K ↦ D v) (congrArg₂ (fderiv K) ?_ ?_)
  · funext w
    simp [writtenInExtChartAt]
  · simp [toConv_counitAlgHom]

/-- **The differential of a homomorphism of points.** The differential at the identity of the
homomorphism of points given by a homomorphism `φ` of smooth Hopf algebras is the dual of the
cotangent map of `φ`. -/
theorem groupLieAlgebraEquiv_groupLieAlgebraMap (φ : H →ₐc[K] H')
    (v : GroupLieAlgebra 𝓘(K, ModelSpace K H' K) (WithConv (H' →ₐ[K] K))) :
    groupLieAlgebraEquiv K H ((BialgHom.mapDomain (A := K) φ).groupLieAlgebraMap
        𝓘(K, ModelSpace K H' K) 𝓘(K, ModelSpace K H K) v) =
      Derivation.dualCotangentMap φ (groupLieAlgebraEquiv K H' v) := by
  ext c
  obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective K H c
  rw [groupLieAlgebraEquiv_cotangentMap, Derivation.dualCotangentMap_apply_cotangentMap,
    groupLieAlgebraEquiv_cotangentMap,
    ← MonoidHom.mvfderiv_comp_one_apply
      ((contMDiff_ofConv_apply (k := K) (r := ω) K h).mdifferentiable (by simp) 1)
      ((φ.contMDiff_mapDomain (r := ω) K).mdifferentiable (by simp) 1)]
  congr 2
  ext x
  simp

end TauCeti.PointTopology
