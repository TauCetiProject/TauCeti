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
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality

/-!
# The big cell of a cocharacter on points

Let `G` be a smooth affine group over a ring `R`, `λ` a cocharacter of `G`, and `E` a local
topological `R`-algebra whose units are open with continuous inversion, for instance a
nonarchimedean local field. Multiplication `U(λ) × P(-λ) → G` is an open immersion, so it is open on `E`-points. Hence
the product of `U(λ)(E)` and a neighbourhood of `1` in `P(-λ)(E)` is a neighbourhood of `1` in
`G(E)`.

## Main results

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

/-- **The big cell is a neighbourhood of the identity.** Let `λ` be a cocharacter of a smooth affine
group over a ring `R`, and `E` a local topological `R`-algebra whose units are open with continuous
inversion. For every neighbourhood `W` of `1` in `G(E)`, the products of a point of `U(λ)(E)` and a
point of `P(-λ)(E)` in `W` form a neighbourhood of `1`. -/
theorem unipotent_mul_parabolic_oppositeCocharacter_inter_mem_nhds_one {R H E : Type u} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H] [CommRing E] [Algebra R E]
    [TopologicalSpace E] [IsTopologicalSemiring E] [IsLocalRing E] [IsOpenUnits E]
    (l : H →ₐc[R] LaurentPolynomial R) {W : Set (WithConv (H →ₐ[R] E))} (hW : W ∈ 𝓝 1) :
    (unipotent E l : Set (WithConv (H →ₐ[R] E))) *
      ((parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) ∩ W) ∈ 𝓝 1 := by
  -- The inclusions of the two subgroups, as maps of points.
  let i := Bialgebra.Quotient.mkBialgHom (R := R) l.unipotentDefiningHopfIdeal.toIdeal
  let j := Bialgebra.Quotient.mkBialgHom (R := R)
    (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  have hi (x : WithConv (_ →ₐ[R] E)) :
      mapDomain i x = toConv (x.ofConv.comp (Ideal.Quotient.mkₐ R _)) := by
    rw [mapDomain_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom]
  have hj (y : WithConv (_ →ₐ[R] E)) :
      mapDomain j y = toConv (y.ofConv.comp (Ideal.Quotient.mkₐ R _)) := by
    rw [mapDomain_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom]
  -- Multiplication of points of the two subgroups is an open map: on points of the product it is
  -- composition with the coordinate map of the big cell.
  let e := AffineGroup.Product.pointsContinuousMulEquiv R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) E
  let μ := fun p : WithConv (_ →ₐ[R] E) × WithConv (_ →ₐ[R] E) ↦ mapDomain i p.1 * mapDomain j p.2
  have hμe : ofConv ∘ μ ∘ e = (fun f ↦ f.comp l.bigCellCoordinateMap) ∘ ofConv := funext fun f ↦ by
    have hf := congrArg ofConv (l.toConv_comp_bigCellCoordinateMap f.ofConv)
    simp only [μ, e, hi, hj, ← hf, Function.comp_apply, mapDomain_apply,
      AffineGroup.Product.pointsContinuousMulEquiv_apply,
      Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom]
  have hμ : IsOpenMap μ := by
    have := l.isOpenImmersion_specMap_bigCellCoordinateMap
    rw [AlgHom.toRingHom_eq_coe] at this
    refine .of_comp (map_continuous e) (EquivLike.surjective e) ?_
    rw [isHomeomorph_ofConv.isOpenEmbedding.isOpenMap_iff, hμe]
    exact (SchemePointTopology.isOpenEmbedding_comap_of_isOpenImmersion
      l.bigCellCoordinateMap).isOpenMap.comp isHomeomorph_ofConv.isOpenMap
  have hμ1 : μ (1, 1) = 1 := by simp only [μ, map_one, mul_one]
  have hjW : mapDomain (A := E) j ⁻¹' W ∈ 𝓝 1 :=
    (continuous_mapDomain j).tendsto' 1 1 (map_one _) hW
  have hO := hμ.image_mem_nhds (prod_mem_nhds (x := 1) univ_mem hjW)
  rw [hμ1] at hO
  refine mem_of_superset hO ?_
  rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
  refine Set.mul_mem_mul ?_ ⟨?_, hy⟩
  · rw [hi]
    exact l.toConv_comp_mkₐ_mem_unipotent x.ofConv
  · rw [hj]
    exact toConv_comp_mkₐ_mem_parabolic _ y.ofConv

end BialgHom
