/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Closed subgroups cut out by Hopf ideals in the point topology

Let `H` be a commutative Hopf algebra over `R` and `I` a Hopf ideal of `H`, cutting out the closed
subgroup scheme `Spec (H ⧸ I)` of `Spec H`. Over a topological `R`-algebra `A` whose points are
closed, its `A`-points `TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I A`, the points vanishing
on `I`, form a closed subgroup of `G(A)` for the point topology: they are the intersection of the
zero sets of the continuous evaluations at the elements of `I`.

## Main declarations

* `TauCeti.PointTopology.isEmbedding_quotientPointsHom`: the point topology on a quotient
  coordinate algebra agrees with the subspace topology on its image.
* `TauCeti.PointTopology.quotientPointsContinuousMulEquiv`: the points of the quotient coordinate
  algebra are the points of the closed subgroup, by a multiplicative homeomorphism.
* `TauCeti.PointTopology.quotientPointsContinuousMulEquiv_mapDomain_quotientConjugationEquiv`:
  under this identification, conjugation on the quotient coordinate algebra by a rational point
  normalizing the closed subgroup is conjugation on the points.
* `TauCeti.PointTopology.isClosed_quotientPointsSubgroup`: over a T1 ring the points of a closed
  subgroup are closed.
* `TauCeti.PointTopology.locallyCompactSpace_quotientPointsSubgroup`: over a locally compact T1
  ring the points of a closed subgroup of finite type are locally compact.
-/

public section

open WithConv TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.PointTopology

variable {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A]

open Topology in
/-- The points of the quotient coordinate algebra embed in the ambient point group for the
evaluation topology, for any topology on the coefficient ring. -/
theorem isEmbedding_quotientPointsHom (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsEmbedding (quotientPointsHom H I (CommAlgCat.of R A)) := by
  rw [coe_quotientPointsHom]
  exact (CommHopfAlgCat.mkQuotient H I).hom.isEmbedding_mapDomain_of_surjective
    (CommHopfAlgCat.mkQuotient_surjective H I)

/-- **The points of a closed subgroup in its own coordinate algebra**: the `A`-points of `H ⧸ I` are
the `A`-points of `Spec H` that kill `I`, by an isomorphism of groups that is a homeomorphism. No
compatibility of the topology of `A` with its ring structure is assumed. -/
noncomputable def quotientPointsContinuousMulEquiv (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) :
    WithConv (H ⧸ I.toIdeal →ₐ[R] A) ≃ₜ* quotientPointsSubgroup H I (CommAlgCat.of R A) :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨(quotientPointsHom H I (CommAlgCat.of R A)).hom,
      (isEmbedding_quotientPointsHom A H I).continuous⟩ (isEmbedding_quotientPointsHom A H I)

/-- The point of `Spec H` attached to a point of `H ⧸ I` is its composite with the quotient map. -/
@[simp]
theorem coe_quotientPointsContinuousMulEquiv_apply (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) (x : WithConv (H ⧸ I.toIdeal →ₐ[R] A)) :
    (quotientPointsContinuousMulEquiv A H I x : WithConv (H →ₐ[R] A)) =
      quotientPointsHom H I (CommAlgCat.of R A) x := by
  rw [quotientPointsContinuousMulEquiv]
  exact congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ x)

/-- The point of `H ⧸ I` attached to a point `y` of the closed subgroup takes the value `y h` at the
class of `h`. -/
@[simp]
theorem quotientPointsContinuousMulEquiv_symm_apply_mk (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) (y : quotientPointsSubgroup H I (CommAlgCat.of R A)) (h : H) :
    ((quotientPointsContinuousMulEquiv A H I).symm y).ofConv (Ideal.Quotient.mk I.toIdeal h) =
      (y : WithConv (H →ₐ[R] A)).ofConv h := by
  obtain ⟨x, rfl⟩ := (quotientPointsContinuousMulEquiv A H I).surjective y
  rw [ContinuousMulEquiv.symm_apply_apply, coe_quotientPointsContinuousMulEquiv_apply]
  exact (quotientPointsHom_apply_apply H I (CommAlgCat.of R A) x h).symm

/-- **Conjugation on the points of a closed subgroup.** For a rational point `g` normalizing the
closed subgroup cut out by `I`, precomposition with the automorphism of `H ⧸ I` given by conjugation
by `g` is conjugation by `g` on the points of the closed subgroup. -/
theorem quotientPointsContinuousMulEquiv_mapDomain_quotientConjugationEquiv {H : Type*}
    [CommRing H] [HopfAlgebra R H] [TopologicalSpace R] (I : HopfIdeal R H)
    {g : WithConv (H →ₐ[R] R)} (hg : I.conjugate g = I) (x : WithConv (H ⧸ I.toIdeal →ₐ[R] R)) :
    quotientPointsContinuousMulEquiv R (.of R H) I
        (BialgHom.mapDomain (I.quotientConjugationEquiv I g hg.symm).toBialgHom x) =
      Subgroup.normalizerConj _
        ⟨g, I.mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self (K := .of R H) g hg⟩
        (quotientPointsContinuousMulEquiv R (.of R H) I x) := by
  have h : quotientPointsHom (.of R H) I (.of R R)
      (BialgHom.mapDomain (I.quotientConjugationEquiv I g hg.symm).toBialgHom x) =
        BialgHom.mapDomain (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
          (quotientPointsHom (.of R H) I (.of R R) x) := by
    rw [coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient, ← MonoidHom.comp_apply,
      ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp,
      I.quotientConjugationEquiv_toBialgHom_comp_mkBialgHom]
  refine Subtype.ext ?_
  rw [Subgroup.coe_normalizerConj_apply, coe_quotientPointsContinuousMulEquiv_apply,
    coe_quotientPointsContinuousMulEquiv_apply]
  exact h.trans (HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self g _)

variable [T1Space A]

/-- Over a T1 topological algebra `A`, the `A`-points of the closed subgroup scheme cut out by a
Hopf ideal `I` form a closed subgroup of the `A`-points of `Spec H`. -/
theorem isClosed_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsClosed (quotientPointsSubgroup H I (CommAlgCat.of R A) : Set (WithConv (H →ₐ[R] A))) := by
  convert isClosed_biInter (fun h (_ : h ∈ I) ↦
    (isClosed_singleton (x := (0 : A))).preimage (continuous_eval_ofConv (k := R) (R := A) h))
    using 1
  ext x
  simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  exact mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) x

/-- The points of a closed subgroup of finite type, with values in a locally compact T1 ring, form
a locally compact group. The ambient group need not be of finite type. -/
instance locallyCompactSpace_quotientPointsSubgroup [IsTopologicalSemiring A]
    [LocallyCompactSpace A] (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ I.toIdeal)] :
    LocallyCompactSpace (quotientPointsSubgroup H I (CommAlgCat.of R A)) :=
  (quotientPointsContinuousMulEquiv A H I).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

end TauCeti.PointTopology
