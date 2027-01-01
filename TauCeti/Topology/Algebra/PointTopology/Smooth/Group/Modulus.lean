/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.MeasureTheory.Measure.Haar.IndexRatio
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Haar

/-!
# The modulus of an automorphism of a smooth affine group over a local field

Let `K` be a nonarchimedean local field and let `G = Spec H` be a smooth affine group over `K`. Its
group of points `G(K) = WithConv (H →ₐ[K] K)` is locally profinite, so every automorphism of it as
a topological group has a modulus `TauCeti.ContinuousAut.modulus`, the factor by which it scales
Haar measure. For an algebraic automorphism, given by an automorphism `φ` of the Hopf algebra `H`,
the modulus is the normalized absolute value of the determinant of the differential of `φ` at the
identity. Applied to conjugation on a smooth closed subgroup, this computes its conjugation modulus
`Subgroup.conjModulus` in terms of the adjoint representation.

The first statement is deduced from the theorem
`mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap` in the namespace
`TauCeti.SchemePointTopology`. That theorem is about the points of `G` as morphisms of schemes, for
a smooth group of a given relative dimension over a normed local field. Here the points are algebra
homomorphisms, no dimension is given, and the topology is that of a valuative local field.

## Main results

* `BialgEquiv.modulus_mapDomainContinuousMulEquiv`: the modulus of the automorphism of `G(K)` given
  by `φ` is `|det dφ|`.
* `TauCeti.HopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet`: the points `N` of
  a smooth closed subgroup have conjugation modulus `|det(Ad(m) | Lie N)|` at a rational point `m`
  normalizing the closed subgroup.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition: the construction of the measure on pp. 192-196, Theorem 3.71, p. 196, and the
  calculation of the modulus of an automorphism on p. 197. The source assumes characteristic zero,
  which is not needed here.
-/

public section

open AlgebraicGeometry CategoryTheory MeasureTheory TauCeti TauCeti.PointTopology
open scoped TauCeti.SchemePointTopology

universe u

variable {K H : Type u} [CommRing H]

/-- The modulus formula over a normed local field, from the formula for the points of the group
scheme `Spec H`. -/
private theorem BialgEquiv.modulus_mapDomainContinuousMulEquiv_of_normed
    [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [HopfAlgebra K H] [Algebra.Smooth K H] (φ : H ≃ₐc[K] H) :
    ContinuousAut.modulus (WithConv (H →ₐ[K] K)) (φ.mapDomainContinuousMulEquiv (R := K)) =
      normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ.toBialgHom)) := by
  let G := (Spec (.of H)).asOver (Spec (.of K))
  -- The structure morphism of `G` is `Spec.algebraMap K H` by definition.
  have hs : Smooth G.hom := smooth_Spec_algebraMap_iff.2 ‹Algebra.Smooth K H›
  obtain ⟨n, hn, -⟩ := GroupScheme.exists_smoothOfRelativeDimension G
  let e := SchemePointTopology.affineContinuousMulEquiv (k := K) (R := K) H
  -- By definition `hopfSpec` sends `H` to the group object `G` (`TauCeti.hopfSpec_obj_eq_asOver`),
  -- so `g`, its multiplicativity and the formula `hg` for its scheme morphism typecheck for `G`.
  let g : G ⟶ G := ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ.toBialgHom).op).hom.hom
  have : IsMonHom g :=
    ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ.toBialgHom).op).hom.isMonHom_hom
  have hg : g.left = Spec.map (CommRingCat.ofHom (φ.toBialgHom : H →+* H)) :=
    hopfSpec_map_hom_hom_left _
  let ψ := ContinuousAut.congr e (φ.mapDomainContinuousMulEquiv (R := K))
  have : LocallyCompactSpace (SchemePointTopology.Points (R := K) G.hom) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : TotallyDisconnectedSpace (SchemePointTopology.Points (R := K) G.hom) :=
    e.toHomeomorph.totallyDisconnectedSpace
  have : T2Space (SchemePointTopology.Points (R := K) G.hom) := e.toHomeomorph.t2Space
  borelize (SchemePointTopology.Points (R := K) G.hom)
  have h := SchemePointTopology.mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap
    (n := n) φ.toBialgHom g hg ψ fun x ↦ by
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [ContinuousAut.congr_apply_apply, e.symm_apply_apply,
        BialgEquiv.mapDomainContinuousMulEquiv_apply, SchemePointTopology.mapMonoidHom_apply,
        SchemePointTopology.map_affineContinuousMulEquiv φ.toBialgHom g hg]
  rw [mulEquivHaarChar_eq_modulus] at h
  rw [← e.modulus_congr]
  exact_mod_cast h

/-- **The modulus of an algebraic automorphism of a smooth affine group over a local field**: let
`φ` be an automorphism of the smooth commutative Hopf algebra `H` over a nonarchimedean local field
`K`. The automorphism of the group of points `WithConv (H →ₐ[K] K)` given by precomposition with
`φ` scales Haar measure by the normalized absolute value of the determinant of the differential of
`φ` at the identity. -/
theorem BialgEquiv.modulus_mapDomainContinuousMulEquiv
    [Field K] [ValuativeRel K] [t : TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [HopfAlgebra K H] [Algebra.Smooth K H] (φ : H ≃ₐc[K] H) :
    ContinuousAut.modulus (WithConv (H →ₐ[K] K)) (φ.mapDomainContinuousMulEquiv (R := K)) =
      normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ.toBialgHom)) := by
  -- The topology `t` is that of the normalized absolute value, for which the formula is known.
  have key (t' : TopologicalSpace K) (_ : IsNonarchimedeanLocalField K)
      (ht : t' = @normalizedNormedFieldTopology K _ _ t _) :
      ContinuousAut.modulus (WithConv (H →ₐ[K] K)) (φ.mapDomainContinuousMulEquiv (R := K)) =
        normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ.toBialgHom)) := by
    subst ht
    let _ := @normalizedNontriviallyNormedField K _ _ t _
    exact φ.modulus_mapDomainContinuousMulEquiv_of_normed
  exact key t inferInstance (normalizedNormedField_topology_eq K).symm

namespace TauCeti.HopfIdeal

/-- **The conjugation modulus of a smooth closed subgroup is the absolute value of the determinant
of the adjoint action**: let `N` be the group of rational points of a smooth closed subgroup of
`Spec H` over a nonarchimedean local field, cut out by the Hopf ideal `I`, and let `m` be a rational
point that normalizes this closed subgroup. Then conjugation by `m` scales Haar measure on `N` by
`|det(Ad(m) | Lie N)|`. -/
theorem conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [HopfAlgebra K H]
    (I : HopfIdeal K H) [Algebra.Smooth K (H ⧸ I.toIdeal)]
    {N : Subgroup (WithConv (H →ₐ[K] K))} [WeaklyLocallyCompactSpace N]
    (hN : N = CommHopfAlgCat.quotientPointsSubgroup (.of K H) I (.of K K))
    (m : Subgroup.normalizer (N : Set (WithConv (H →ₐ[K] K))))
    (hm : (m : WithConv (H →ₐ[K] K)) ∈ MulAction.stabilizer (WithConv (H →ₐ[K] K)) I) :
    N.conjModulus m = normalizedAbsoluteValue K (I.stabilizerAdjointDet ⟨m, hm⟩ : Kˣ) := by
  subst hN
  have hI : I.conjugate m = I := mem_stabilizer_iff_conjugate_eq_self.mp hm
  rw [Subgroup.conjModulus_apply,
    ← I.projectiveDet_dualCotangentMap_quotientConjugationEquiv ⟨m, hm⟩,
    LinearMap.projectiveDet_eq_det, ← BialgEquiv.modulus_mapDomainContinuousMulEquiv]
  refine ((quotientPointsSubgroupContinuousMulEquiv K
    (.of K H) I).modulus_eq_modulus_of_forall_apply_eq fun x ↦ ?_).symm
  rw [BialgEquiv.mapDomainContinuousMulEquiv_apply]
  refine Subtype.ext ?_
  rw [Subgroup.coe_normalizerConj_apply, InvMemClass.coe_inv]
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    coe_quotientPointsSubgroupContinuousMulEquiv_mapDomain_quotientConjugationEquiv
      K I I m hI.symm x

end TauCeti.HopfIdeal
