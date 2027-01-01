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
import TauCeti.Geometry.Lie.Haar.LocalField
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Haar.IndexRatio
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.LieAlgebra

/-!
# The modulus of an automorphism of a smooth affine group over a local field

Let `K` be a nonarchimedean local field and let `G = Spec H` be a smooth affine group over `K`. Its
group of points `G(K) = WithConv (H →ₐ[K] K)` is locally profinite, so every automorphism of it as
a topological group has a modulus `TauCeti.ContinuousAut.modulus`, the factor by which it scales
Haar measure. For an algebraic automorphism, given by an automorphism `φ` of the Hopf algebra `H`,
the modulus is the normalized absolute value of the determinant of the differential of `φ` at the
identity. Applied to conjugation on a smooth closed subgroup, this computes its conjugation modulus
`Subgroup.conjModulus` in terms of the adjoint representation.

The first statement is deduced from `TauCeti.Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det`,
the same formula for an analytic Lie group over a normed local field. Here the topology is that of a
valuative local field.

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

open MeasureTheory TauCeti TauCeti.PointTopology
open scoped ContDiff Manifold

universe u

variable {K H : Type u} [CommRing H]

/-- The modulus formula over a normed local field, from the formula for analytic Lie groups. -/
private theorem BialgEquiv.modulus_mapDomainContinuousMulEquiv_of_normed
    [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [HopfAlgebra K H] [Algebra.Smooth K H] (φ : H ≃ₐc[K] H) :
    ContinuousAut.modulus (WithConv (H →ₐ[K] K)) (φ.mapDomainContinuousMulEquiv (R := K)) =
      normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ.toBialgHom)) := by
  let ψ := φ.mapDomainContinuousMulEquiv (R := K)
  have hψ : (ψ : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] K)) =
      BialgHom.mapDomain φ.toBialgHom := MonoidHom.ext φ.mapDomainContinuousMulEquiv_apply
  have han : ContMDiff 𝓘(K, ModelSpace K H K) 𝓘(K, ModelSpace K H K) ω ψ := by
    rw [φ.coe_mapDomainContinuousMulEquiv]
    exact φ.toBialgHom.contMDiff_mapDomain K
  borelize (WithConv (H →ₐ[K] K))
  have h := Lie.mulEquivHaarChar_eq_normalizedAbsoluteValue_det ψ han.contMDiffAt
  rw [mulEquivHaarChar_eq_modulus, hψ,
    LinearMap.det_eq_of_comp_eq (g := Derivation.dualCotangentMap φ.toBialgHom)
      (groupLieAlgebraEquiv K H) (LinearMap.ext fun v ↦
        groupLieAlgebraEquiv_groupLieAlgebraMap φ.toBialgHom v)] at h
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
