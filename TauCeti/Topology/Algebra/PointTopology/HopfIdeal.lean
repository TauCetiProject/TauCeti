/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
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
* `TauCeti.PointTopology.quotientPointsSubgroupContinuousMulEquiv` is a multiplicative
  homeomorphism from the points of the quotient onto the subgroup vanishing on the ideal.
* `TauCeti.PointTopology.quotientPointsMap` is the continuous homomorphism on points induced by a
  homomorphism from the closed subgroup to another affine group. Its kernel, inverse images and
  surjectivity do not depend on the topology, see
  `TauCeti/Algebra/AlgebraicGroup/HopfIdeal/Points/Map.lean`.
  `TauCeti.PointTopology.isOpenQuotientMap_quotientPointsMap` says that it is an open quotient map
  if it is surjective, for a `σ`-compact locally compact Hausdorff topological ring `A` and groups
  whose base changes to `A` are of finite type.
* `coe_quotientPointsSubgroupContinuousMulEquiv_mapDomain_quotientConjugationEquiv`:
  under these identifications, the coordinate isomorphism between a closed subgroup and its
  conjugate by a rational point is conjugation on the points with values in any algebra.
* `TauCeti.PointTopology.isClosedEmbedding_quotientPointsHom`: over a T1 ring, the map on
  points induced by a quotient is a closed embedding.
* `TauCeti.PointTopology.isClosed_quotientPointsSubgroup`: over a T1 ring the points of a closed
  subgroup are closed.
* `TauCeti.PointTopology.locallyCompactSpace_quotientPointsSubgroup`: the points of a closed
  subgroup are locally compact if the points of the quotient Hopf algebra are.
-/

public section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat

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

/-- A multiplicative homeomorphism from the points of the quotient Hopf algebra to the
subgroup of ambient points vanishing on `I`. This works for any topology on `A`. If
`[IsTopologicalSemiring A]`, both sides are topological groups. -/
noncomputable def quotientPointsSubgroupContinuousMulEquiv :
    WithConv (CommHopfAlgCat.quotient H I →ₐ[R] A) ≃ₜ*
      quotientPointsSubgroup H I (CommAlgCat.of R A) :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨(quotientPointsHom H I (CommAlgCat.of R A)).hom,
      (isEmbedding_quotientPointsHom A H I).continuous⟩
    (isEmbedding_quotientPointsHom A H I)

-- Index by the equivalence itself. Indexing its source type unfolds the quotient
-- carrier when building the key and misses applications to a variable Hopf algebra.
/-- The forward map includes the quotient point in the ambient group. -/
@[simp]
theorem coe_quotientPointsSubgroupContinuousMulEquiv_apply
    (x : WithConv (CommHopfAlgCat.quotient H I →ₐ[R] A)) :
    (DFunLike.coe (F := no_index _) (α := no_index _)
      (quotientPointsSubgroupContinuousMulEquiv A H I) x : WithConv (H →ₐ[R] A)) =
      quotientPointsHom H I (CommAlgCat.of R A) x :=
  congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ x)

/-- A point of the subgroup, viewed as a quotient point and then included in the
ambient group, recovers its underlying point. -/
@[simp]
theorem quotientPointsHom_quotientPointsSubgroupContinuousMulEquiv_symm
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    quotientPointsHom H I (CommAlgCat.of R A)
      ((quotientPointsSubgroupContinuousMulEquiv A H I).symm g) = g.val := by
  rw [← coe_quotientPointsSubgroupContinuousMulEquiv_apply]
  exact congrArg Subtype.val ((quotientPointsSubgroupContinuousMulEquiv A H I).apply_symm_apply g)

-- Index the coercion by the continuous equivalence, as for the evaluation rule above.
/-- Forgetting the topology recovers the component of the algebraic isomorphism. -/
@[simp]
theorem quotientPointsSubgroupContinuousMulEquiv_toMulEquiv :
    MulEquivClass.toMulEquiv (F := no_index _) (α := no_index _) (β := no_index _)
      (quotientPointsSubgroupContinuousMulEquiv A H I) =
      (quotientPointsSubgroupIso H I (CommAlgCat.of R A)).groupIsoToMulEquiv := by
  refine MulEquiv.ext fun x ↦ ?_
  rw [MulEquiv.coe_toMulEquiv]
  -- The forward function of `groupIsoToMulEquiv` is the underlying group morphism
  -- by definition. Expose that morphism so the evaluation formula matches.
  change _ = (quotientPointsSubgroupIso H I (CommAlgCat.of R A)).hom x
  rw [quotientPointsSubgroupIso_hom_apply]
  exact Subtype.ext (coe_quotientPointsSubgroupContinuousMulEquiv_apply A H I x)

/-- The inverse factors the ambient point through the quotient by `I`. -/
theorem quotientPointsSubgroupContinuousMulEquiv_symm_apply
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    (quotientPointsSubgroupContinuousMulEquiv A H I).symm g =
      liftQuotientPoint H I (CommAlgCat.of R A) g
        ((mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).mp g.property) := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_quotientPointsSubgroupContinuousMulEquiv_apply, quotientPointsHom_liftQuotientPoint]

-- Again index by the equivalence, for both bundled and unbundled Hopf algebras.
/-- To evaluate the inverse on a residue class, evaluate the ambient point on a representative. -/
@[simp]
theorem quotientPointsSubgroupContinuousMulEquiv_symm_apply_mk
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) (h : H) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      ((quotientPointsSubgroupContinuousMulEquiv A H I).symm
        (M := no_index _) (N := no_index _) g).ofConv
      (no_index (Ideal.Quotient.mk I.toIdeal h)) = g.val.ofConv h := by
  rw [quotientPointsSubgroupContinuousMulEquiv_symm_apply, liftQuotientPoint_mk]

end

/-! ### Points of homomorphisms from a closed subgroup -/

section Map

variable {H K : _root_.CommHopfAlgCat.{u} R} {I : HopfIdeal R H}

/-- Let `I` cut out a closed subgroup `P` of an affine group `G`, and let `p` be the coordinate map
of a homomorphism `P → M`. This is the continuous homomorphism `P(A) → M(A)` that it induces, with
`P(A)` realised as a subgroup of `G(A)`. The underlying homomorphism of groups is
`TauCeti.CommHopfAlgCat.quotientPointsMap`. -/
noncomputable def quotientPointsMap (p : K ⟶ CommHopfAlgCat.quotient H I) :
    quotientPointsSubgroup H I (CommAlgCat.of R A) →ₜ* WithConv (K →ₐ[R] A) where
  toMonoidHom := CommHopfAlgCat.quotientPointsMap A p
  continuous_toFun := ((BialgHom.continuous_mapDomain p.hom).comp
    (map_continuous (quotientPointsSubgroupContinuousMulEquiv A H I).symm)).congr fun g ↦ by
      rw [Function.comp_apply, quotientPointsSubgroupContinuousMulEquiv_symm_apply]
      exact (quotientPointsMap_apply p g).symm

variable {A}

/-- Forgetting the topology recovers the homomorphism of groups. -/
@[simp]
theorem coe_quotientPointsMap (p : K ⟶ CommHopfAlgCat.quotient H I) :
    ⇑(quotientPointsMap A p) = CommHopfAlgCat.quotientPointsMap A p :=
  (rfl)

/-- Forgetting the topology recovers the homomorphism of groups, as a bundled homomorphism. -/
@[simp]
theorem toMonoidHom_quotientPointsMap (p : K ⟶ CommHopfAlgCat.quotient H I) :
    (quotientPointsMap A p : quotientPointsSubgroup H I (CommAlgCat.of R A) →*
      WithConv (K →ₐ[R] A)) = CommHopfAlgCat.quotientPointsMap A p :=
  (rfl)

/-- The continuous homomorphism on points of a composite `P → M → M'` is the composite of the
continuous homomorphisms on points. -/
theorem quotientPointsMap_comp {K' : _root_.CommHopfAlgCat.{u} R} (f : K' ⟶ K)
    (p : K ⟶ CommHopfAlgCat.quotient H I) : quotientPointsMap A (f ≫ p) =
      (⟨BialgHom.mapDomain f.hom, BialgHom.continuous_mapDomain f.hom⟩ :
        WithConv (K →ₐ[R] A) →ₜ* WithConv (K' →ₐ[R] A)).comp (quotientPointsMap A p) :=
  ContinuousMonoidHom.toMonoidHom_injective (CommHopfAlgCat.quotientPointsMap_comp f p)

end Map

/-- **Conjugation on the points of a closed subgroup.** Let `I` cut out the closed subgroup `N`, and
let `J` cut out `gNg⁻¹` for a rational point `g`. Precomposition with the coordinate isomorphism
from `H ⧸ J` to `H ⧸ I` sends a point `x` of `N` to the point `gxg⁻¹` of `gNg⁻¹`, with values in any
algebra `A`. -/
theorem coe_quotientPointsSubgroupContinuousMulEquiv_mapDomain_quotientConjugationEquiv {H : Type*}
    [CommRing H] [HopfAlgebra R H] (I J : HopfIdeal R H) (g : WithConv (H →ₐ[R] R))
    (hJ : J = I.conjugate g) (x : WithConv (H ⧸ I.toIdeal →ₐ[R] A)) :
    (quotientPointsSubgroupContinuousMulEquiv A (.of R H) J
        (BialgHom.mapDomain (I.quotientConjugationEquiv J g hJ).toBialgHom x) :
          WithConv (H →ₐ[R] A)) =
      AlgHom.mapValue (Algebra.ofId R A) g *
        (quotientPointsSubgroupContinuousMulEquiv A (.of R H) I x : WithConv (H →ₐ[R] A)) *
          (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  have h := congrArg (fun f ↦ BialgHom.mapDomain (A := A) f x)
    (I.quotientConjugationEquiv_toBialgHom_comp_mkBialgHom J g hJ)
  simp only [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv] at h
  rw [coe_quotientPointsSubgroupContinuousMulEquiv_apply,
    coe_quotientPointsSubgroupContinuousMulEquiv_apply, coe_quotientPointsHom,
    coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient, CommHopfAlgCat.hom_mkQuotient]
  exact h

/-- The points of a closed subgroup cut out by a Hopf ideal are a locally compact subgroup of the
ambient points if the points of the quotient Hopf algebra are a locally compact space. This holds,
for example, over a locally compact T1 topological ring if the closed subgroup is of finite type.
The ambient group need not be of finite type. -/
instance locallyCompactSpace_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) [LocallyCompactSpace (WithConv ((H ⧸ I.toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (quotientPointsSubgroup H I (CommAlgCat.of R A)) :=
  (quotientPointsSubgroupContinuousMulEquiv A H I).symm.toHomeomorph.isClosedEmbedding
    |>.locallyCompactSpace

/-- The points of a closed subgroup cut out by a Hopf ideal are a second countable space if the
points of the quotient Hopf algebra are. This holds, for example, over a second countable
topological ring if the closed subgroup is of finite type. The ambient group need not be of finite
type. -/
instance secondCountableTopology_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) [SecondCountableTopology (WithConv ((H ⧸ I.toIdeal) →ₐ[R] A))] :
    SecondCountableTopology (quotientPointsSubgroup H I (CommAlgCat.of R A)) :=
  (quotientPointsSubgroupContinuousMulEquiv A H I).symm.toHomeomorph.isEmbedding
    |>.secondCountableTopology

variable [T1Space A]

open Topology in
/-- For T1 coefficients, precomposition with the quotient by a Hopf ideal gives a closed
embedding for the evaluation topologies. -/
theorem isClosedEmbedding_quotientPointsHom (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsClosedEmbedding (quotientPointsHom H I (CommAlgCat.of R A)) := by
  rw [coe_quotientPointsHom]
  exact BialgHom.isClosedEmbedding_mapDomain_of_surjective
    (CommHopfAlgCat.mkQuotient_surjective H I)

/-- Over a T1 topological algebra `A`, the `A`-points of the closed subgroup scheme cut out by a
Hopf ideal `I` form a closed subgroup of the `A`-points of `Spec H`. -/
theorem isClosed_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsClosed (quotientPointsSubgroup H I (CommAlgCat.of R A) : Set (WithConv (H →ₐ[R] A))) :=
  (isClosedEmbedding_quotientPointsHom A H I).isClosed_range

variable {A}

open scoped TensorProduct in
omit [T1Space A] in
/-- **Surjective homomorphisms on points are open quotient maps**, for points in a `σ`-compact
locally compact Hausdorff topological ring `A`, for instance a second countable one, of affine
groups `P` and `M` whose base changes to `A` are of finite type, in particular if `P` and `M` are.
Here `P(A)` is realised as a subgroup of `G(A)`; see `BialgHom.isOpenQuotientMap_mapDomain` for a
homomorphism without an ambient group. -/
theorem isOpenQuotientMap_quotientPointsMap [IsTopologicalRing A] [T2Space A]
    [LocallyCompactSpace A] [SigmaCompactSpace A] {H K : _root_.CommHopfAlgCat.{u} R}
    {I : HopfIdeal R H}
    [Algebra.FiniteType A (A ⊗[R] CommHopfAlgCat.quotient H I)] [Algebra.FiniteType A (A ⊗[R] K)]
    (p : K ⟶ CommHopfAlgCat.quotient H I) (hp : Function.Surjective (quotientPointsMap A p)) :
    IsOpenQuotientMap (quotientPointsMap A p) := by
  have h : ⇑(quotientPointsMap A p) = BialgHom.mapDomain (A := A) p.hom ∘
      (quotientPointsSubgroupContinuousMulEquiv A H I).symm := funext fun g ↦ by
    rw [coe_quotientPointsMap, quotientPointsMap_apply, Function.comp_apply,
      quotientPointsSubgroupContinuousMulEquiv_symm_apply]
  rw [h] at hp ⊢
  exact (p.hom.isOpenQuotientMap_mapDomain hp.of_comp).comp
    (quotientPointsSubgroupContinuousMulEquiv A H I).symm.toHomeomorph.isOpenQuotientMap

end TauCeti.PointTopology
