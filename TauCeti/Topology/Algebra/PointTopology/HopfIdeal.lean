/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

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
  homomorphism from the closed subgroup to another affine group;
  `TauCeti.PointTopology.quotientPointsMap_mem_quotientPointsSubgroup_iff` computes inverse images
  of closed subgroups, `TauCeti.PointTopology.ker_quotientPointsMap` computes its kernel, and
  `TauCeti.PointTopology.isQuotientMap_quotientPointsMap` says that it is a quotient map if it is
  surjective, for a `σ`-compact locally compact Hausdorff topological ring `A` and groups whose base
  changes to `A` are of finite type.
* `coe_quotientPointsSubgroupContinuousMulEquiv_mapDomain_quotientConjugationEquiv`:
  under these identifications, the coordinate isomorphism between a closed subgroup and its
  conjugate by a rational point is conjugation on the points with values in any algebra.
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
`P(A)` realised as a subgroup of `G(A)`. For a parabolic subgroup `P`, the main case is the
projection onto its Levi quotient. -/
noncomputable def quotientPointsMap (p : K ⟶ CommHopfAlgCat.quotient H I) :
    quotientPointsSubgroup H I (CommAlgCat.of R A) →ₜ* WithConv (K →ₐ[R] A) :=
  ContinuousMonoidHom.comp ⟨BialgHom.mapDomain p.hom, BialgHom.continuous_mapDomain p.hom⟩
    (quotientPointsSubgroupContinuousMulEquiv A H I).symm.toContinuousMonoidHom

variable {A}

/-- The map on points is composition with `p`, after a point of `P(A)` in `G(A)` is regarded as a
point of the coordinate algebra of `P`. -/
theorem quotientPointsMap_apply (p : K ⟶ CommHopfAlgCat.quotient H I)
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    quotientPointsMap A p g =
      BialgHom.mapDomain p.hom ((quotientPointsSubgroupContinuousMulEquiv A H I).symm g) := by
  rfl

-- Index by the map itself, as for the evaluation rules of the equivalence above.
/-- To evaluate the image of a point `g` at a function `a` on `M`, evaluate `g`, as a point of the
coordinate algebra of `P`, at the pullback of `a`. -/
@[simp]
theorem quotientPointsMap_apply_apply (p : K ⟶ CommHopfAlgCat.quotient H I)
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) (a : K) :
    (DFunLike.coe (F := no_index _) (α := no_index _) (quotientPointsMap A p) g).ofConv a =
      ((quotientPointsSubgroupContinuousMulEquiv A H I).symm g).ofConv (p.hom a) := by
  rw [quotientPointsMap_apply, BialgHom.mapDomain_apply]
  -- Both sides evaluate the composite of `p` and the point at `a`.
  exact AlgHom.comp_apply _ _ a

/-- The map `P(A) → M(A)` takes the point of `P` with coordinates `x` to the composite of `p` and
`x`. -/
@[simp]
theorem quotientPointsMap_quotientPointsSubgroupContinuousMulEquiv
    (p : K ⟶ CommHopfAlgCat.quotient H I) (x : WithConv (CommHopfAlgCat.quotient H I →ₐ[R] A)) :
    quotientPointsMap A p (quotientPointsSubgroupContinuousMulEquiv A H I x) =
      BialgHom.mapDomain p.hom x := by
  rw [quotientPointsMap_apply, ContinuousMulEquiv.symm_apply_apply]

/-- **Inverse images of closed subgroups.** Let `J` cut out a closed subgroup `Q` of `M`. The map
`P(A) → M(A)` takes a point `g` into `Q(A)` exactly when `g` is a point of the inverse image of `Q`
in `P`, viewed as a closed subgroup of `G`. -/
theorem quotientPointsMap_mem_quotientPointsSubgroup_iff (p : K ⟶ CommHopfAlgCat.quotient H I)
    {J : HopfIdeal R K} {g : quotientPointsSubgroup H I (CommAlgCat.of R A)} :
    quotientPointsMap A p g ∈ quotientPointsSubgroup K J (CommAlgCat.of R A) ↔
      g.val ∈ quotientPointsSubgroup H
        ((J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
          (CommHopfAlgCat.mkQuotient_surjective H I)) (CommAlgCat.of R A) := by
  obtain ⟨x, rfl⟩ := (quotientPointsSubgroupContinuousMulEquiv A H I).surjective g
  rw [quotientPointsMap_quotientPointsSubgroupContinuousMulEquiv,
    coe_quotientPointsSubgroupContinuousMulEquiv_apply, coe_quotientPointsHom]
  have h := Subgroup.ext_iff.mp (quotientPointsSubgroup_map_eq_comap p J (CommAlgCat.of R A)) x
  exact h.symm.trans
    (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
      (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective H I)
      (J.map p.hom) (CommAlgCat.of R A) x).symm

/-- The kernel of `P(A) → M(A)` consists of the points of the kernel of `P → M`. -/
theorem ker_quotientPointsMap (p : K ⟶ CommHopfAlgCat.quotient H I) :
    (quotientPointsMap A p :
      quotientPointsSubgroup H I (CommAlgCat.of R A) →* WithConv (K →ₐ[R] A)).ker =
      (quotientPointsSubgroup H
        ((kernelHopfIdeal p).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
          (CommHopfAlgCat.mkQuotient_surjective H I)) (CommAlgCat.of R A)).subgroupOf _ := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, kernelHopfIdeal_def]
  exact (mem_quotientPointsSubgroup_augmentation_iff K (CommAlgCat.of R A) _).symm.trans
    (quotientPointsMap_mem_quotientPointsSubgroup_iff p)

/-- If `P → M` has a section `M → P`, with coordinate map `q`, then `P(A) → M(A)` is surjective.
This applies to the projection of a parabolic subgroup onto a Levi factor. -/
theorem quotientPointsMap_surjective_of_comp_eq_id (p : K ⟶ CommHopfAlgCat.quotient H I)
    {q : CommHopfAlgCat.quotient H I ⟶ K} (hpq : p ≫ q = 𝟙 K) :
    Function.Surjective (quotientPointsMap A p) := fun y ↦
  ⟨quotientPointsSubgroupContinuousMulEquiv A H I (BialgHom.mapDomain q.hom y), by
    rw [quotientPointsMap_quotientPointsSubgroupContinuousMulEquiv, ← MonoidHom.comp_apply,
      ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hpq]
    exact congr($(BialgHom.mapDomain_id) y)⟩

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

variable {A}

open scoped TensorProduct in
omit [T1Space A] in
/-- **Surjective homomorphisms on points are quotient maps**, for points in a `σ`-compact locally
compact Hausdorff topological ring `A`, for instance a second countable one, of affine groups `P`
and `M` whose base changes to `A` are of finite type, in particular if `P` and `M` are. This is the
open mapping theorem for `σ`-compact groups. -/
theorem isQuotientMap_quotientPointsMap [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A]
    [SigmaCompactSpace A] {H K : _root_.CommHopfAlgCat.{u} R} {I : HopfIdeal R H}
    [Algebra.FiniteType A (A ⊗[R] CommHopfAlgCat.quotient H I)] [Algebra.FiniteType A (A ⊗[R] K)]
    (p : K ⟶ CommHopfAlgCat.quotient H I) (hp : Function.Surjective (quotientPointsMap A p)) :
    Topology.IsQuotientMap (quotientPointsMap A p) := by
  have h : ⇑(quotientPointsMap A p) = BialgHom.mapDomain (A := A) p.hom ∘
      (quotientPointsSubgroupContinuousMulEquiv A H I).symm := funext (quotientPointsMap_apply p)
  have hc := map_continuous (quotientPointsMap A p)
  rw [h] at hp hc ⊢
  exact ((MonoidHom.isOpenMap_of_sigmaCompact _ hp.of_comp
    (BialgHom.continuous_mapDomain p.hom)).comp
      (quotientPointsSubgroupContinuousMulEquiv A H I).symm.isOpenMap).isQuotientMap hc hp

end TauCeti.PointTopology
