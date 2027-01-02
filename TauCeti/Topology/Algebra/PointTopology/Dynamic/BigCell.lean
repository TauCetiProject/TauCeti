/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Product.Topology
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality

/-!
# The big cell of a cocharacter on points

Let `G` be a smooth affine group over a ring `R`, `λ` a cocharacter of `G`, and `E` a local
topological `R`-algebra whose units are open with continuous inversion, for instance a
nonarchimedean local field. Multiplication `U(λ) × P(-λ) → G` is an open immersion, so it is an open
embedding on `E`-points. Hence the product of `U(λ)(E)` and a neighbourhood of `1` in `P(-λ)(E)` is
a neighbourhood of `1` in `G(E)`. The two factors of a point of the big cell depend continuously on
the point, so for the points of a compact subset of the big cell they stay in compact sets.

## Main results

* `BialgHom.isOpenEmbedding_unipotent_mul_parabolic_oppositeCocharacter`: for smooth `G` the
  multiplication `U(λ)(E) × P(-λ)(E) → G(E)` is an open embedding.
* `BialgHom.exists_isCompact_subset_unipotent_forall_mem`: the factors in `U(λ)(E)` of the points of
  a compact subset of the big cell lie in a compact set.
* `BialgHom.unipotent_mul_parabolic_oppositeCocharacter_inter_mem_nhds_one`: for smooth `G` the
  products of points of `U(λ)(E)` and points of `P(-λ)(E)` close to `1` form a neighbourhood of `1`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open Filter TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology WithConv
open scoped Pointwise TensorProduct

universe u

namespace BialgHom

variable {R H E : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]
  [CommRing E] [Algebra R E] [TopologicalSpace E] [IsTopologicalSemiring E] [IsLocalRing E]
  [IsOpenUnits E]

omit [Algebra.Smooth R H] [IsTopologicalSemiring E] [IsLocalRing E] [IsOpenUnits E] in
/-- If the `E`-points of the closed subgroup cut out by `I` are `S`, then `S` is homeomorphic to the
points of the quotient Hopf algebra. -/
private theorem exists_homeomorph_of_quotientPointsSubgroup_eq {I : HopfIdeal R H}
    {S : Subgroup (WithConv (H →ₐ[R] E))}
    (h : CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R E) = S) :
    ∃ i : WithConv (H ⧸ I.toIdeal →ₐ[R] E) ≃ₜ S, ∀ x, (i x : WithConv (H →ₐ[R] E)) =
      toConv (x.ofConv.comp (Ideal.Quotient.mkₐ R _)) := by
  subst h
  refine ⟨(quotientPointsSubgroupContinuousMulEquiv E (.of R H) I).toHomeomorph, fun x ↦ ?_⟩
  refine (coe_quotientPointsSubgroupContinuousMulEquiv_apply E (.of R H) I x).trans ?_
  rw [CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.hom_mkQuotient,
    Bialgebra.Quotient.mkBialgHom_toAlgHom]

/-- **The big cell is open, and its points are pairs of points.** Let `λ` be a cocharacter of a
smooth affine group over a ring `R`, and `E` a local topological `R`-algebra whose units are open
with continuous inversion. Multiplication `U(λ)(E) × P(-λ)(E) → G(E)` is an open embedding. -/
theorem isOpenEmbedding_unipotent_mul_parabolic_oppositeCocharacter
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsOpenEmbedding fun x : unipotent E l × parabolic E l.oppositeCocharacter ↦
      (x.1 * x.2 : WithConv (H →ₐ[R] E)) := by
  -- The two subgroups are the points of closed subgroup schemes.
  obtain ⟨i, hi⟩ := exists_homeomorph_of_quotientPointsSubgroup_eq
    (quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := E) l)
  obtain ⟨j, hj⟩ := exists_homeomorph_of_quotientPointsSubgroup_eq
    (quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := E) l.oppositeCocharacter)
  -- On points of the product of these schemes, multiplication is composition with the coordinate
  -- map of the big cell.
  let e := (AffineGroup.Product.pointsContinuousMulEquiv R
    (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) E).toHomeomorph.trans
      (i.prodCongr j)
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  rw [AlgHom.toRingHom_eq_coe] at this
  rw [← IsOpenEmbedding.of_comp_iff _ isHomeomorph_ofConv.isOpenEmbedding]
  convert (SchemePointTopology.isOpenEmbedding_comap_of_isOpenImmersion
    l.bigCellCoordinateMap).comp (isHomeomorph_ofConv.isOpenEmbedding.comp
      e.symm.isOpenEmbedding) using 1
  refine funext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := e.surjective x
  simp only [Function.comp_apply, e.symm_apply_apply]
  refine Eq.trans ?_ (congrArg ofConv (l.toConv_comp_bigCellCoordinateMap f.ofConv)).symm
  have hef : e f = (i (mapDomain Bialgebra.TensorProduct.includeLeft f),
      j (mapDomain Bialgebra.TensorProduct.includeRight f)) :=
    congrArg (Prod.map i j) (AffineGroup.Product.pointsContinuousMulEquiv_apply f)
  rw [hef, hi, hj, mapDomain_apply, mapDomain_apply, ofConv_toConv, ofConv_toConv,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom]

/-- The factors in `U(λ)(E)` of the points of a compact subset of the big cell `U(λ)(E) P(-λ)(E)`
lie in a compact subset of `U(λ)(E)`. -/
theorem exists_isCompact_subset_unipotent_forall_mem (l : H →ₐc[R] LaurentPolynomial R)
    {S : Set (WithConv (H →ₐ[R] E))} (hS : IsCompact S)
    (hSl : S ⊆ (unipotent E l : Set (WithConv (H →ₐ[R] E))) * parabolic E l.oppositeCocharacter) :
    ∃ N ⊆ (unipotent E l : Set (WithConv (H →ₐ[R] E))), IsCompact N ∧
      ∀ u ∈ unipotent E l, ∀ q ∈ parabolic E l.oppositeCocharacter, u * q ∈ S → u ∈ N := by
  have h := l.isOpenEmbedding_unipotent_mul_parabolic_oppositeCocharacter (E := E)
  refine ⟨_, ?_, (h.isInducing.isCompact_preimage' hS fun x hx ↦ ?_).image
    (continuous_subtypeVal.comp continuous_fst), fun u hu q hq huq ↦
      ⟨(⟨u, hu⟩, ⟨q, hq⟩), huq, rfl⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.1.property
  · obtain ⟨u, hu, q, hq, rfl⟩ := hSl hx
    exact ⟨(⟨u, hu⟩, ⟨q, hq⟩), rfl⟩

/-- **The big cell is a neighbourhood of the identity.** Let `λ` be a cocharacter of a smooth affine
group over a ring `R`, and `E` a local topological `R`-algebra whose units are open with continuous
inversion. For every neighbourhood `W` of `1` in `G(E)`, the products of a point of `U(λ)(E)` and a
point of `P(-λ)(E)` in `W` form a neighbourhood of `1`. -/
theorem unipotent_mul_parabolic_oppositeCocharacter_inter_mem_nhds_one
    (l : H →ₐc[R] LaurentPolynomial R) {W : Set (WithConv (H →ₐ[R] E))} (hW : W ∈ 𝓝 1) :
    (unipotent E l : Set (WithConv (H →ₐ[R] E))) *
      ((parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) ∩ W) ∈ 𝓝 1 := by
  have h := l.isOpenEmbedding_unipotent_mul_parabolic_oppositeCocharacter.isOpenMap.image_mem_nhds
    (prod_mem_nhds (x := (1 : unipotent E l)) (y := (1 : parabolic E l.oppositeCocharacter))
      univ_mem (continuous_subtypeVal.tendsto' 1 1 rfl hW))
  rw [Subgroup.coe_one, Subgroup.coe_one, mul_one] at h
  refine mem_of_superset h ?_
  rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
  exact Set.mul_mem_mul x.property ⟨y.property, hy⟩

end BialgHom
