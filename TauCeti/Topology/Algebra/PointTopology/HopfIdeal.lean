/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.Group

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
* `TauCeti.PointTopology.quotientPointsSubgroupContinuousMulEquiv` identifies the topological
  group of points of the quotient with the subgroup of ambient points vanishing on the ideal.
* `TauCeti.PointTopology.isClosed_quotientPointsSubgroup` and
  `TauCeti.PointTopology.isClosedEmbedding_quotientPointsHom` give closedness over a T1 space.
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

section

variable (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The points of the quotient Hopf algebra identify as a topological group with the subgroup
of ambient points vanishing on `I`. No separation axiom on `A` is needed. -/
@[expose] noncomputable def quotientPointsSubgroupContinuousMulEquiv :
    WithConv (CommHopfAlgCat.quotient H I →ₐ[R] A) ≃ₜ*
      quotientPointsSubgroup H I (CommAlgCat.of R A) :=
  ContinuousMulEquiv.mk' (isEmbedding_quotientPointsHom A H I).toHomeomorph
    (map_mul (quotientPointsHom H I (CommAlgCat.of R A)).hom.rangeRestrict)

-- Use both point formulas with `rw`. The simplifier's index misses them even on their own
-- left-hand sides unless the ambient algebra and ideal are supplied explicitly.
/-- The forward map includes the quotient point in the ambient group. -/
theorem coe_quotientPointsSubgroupContinuousMulEquiv_apply
    (x : WithConv (CommHopfAlgCat.quotient H I →ₐ[R] A)) :
    (quotientPointsSubgroupContinuousMulEquiv A H I x : WithConv (H →ₐ[R] A)) =
      quotientPointsHom H I (CommAlgCat.of R A) x :=
  rfl

/-- The inverse factors the ambient point through the quotient by `I`. -/
theorem quotientPointsSubgroupContinuousMulEquiv_symm_apply
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    (quotientPointsSubgroupContinuousMulEquiv A H I).symm g =
      liftQuotientPoint H I (CommAlgCat.of R A) g
        ((mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).mp g.property) := by
  apply quotientPointsHom_injective H I (CommAlgCat.of R A)
  rw [quotientPointsHom_liftQuotientPoint, ← coe_quotientPointsSubgroupContinuousMulEquiv_apply,
    ContinuousMulEquiv.apply_symm_apply]

end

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

/-- Inclusion of the points cut out by a Hopf ideal is a closed embedding over a T1 space.
In particular, a compact set of ambient points cuts out a compact set of quotient points. -/
theorem isClosedEmbedding_quotientPointsHom (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) :
    Topology.IsClosedEmbedding (quotientPointsHom H I (CommAlgCat.of R A)) :=
  ⟨isEmbedding_quotientPointsHom A H I, isClosed_quotientPointsSubgroup A H I⟩

end TauCeti.PointTopology
