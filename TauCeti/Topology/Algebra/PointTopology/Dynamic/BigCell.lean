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
topological `R`-algebra whose units are open with continuous inversion, for instance a topological
field. Multiplication `U(λ) × P(-λ) → G` is an open immersion, so it is open on `E`-points. Hence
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
  let I := l.unipotentDefiningHopfIdeal
  let J := parabolicDefiningHopfIdeal l.oppositeCocharacter
  let i := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  let j := Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal
  let e := AffineGroup.Product.pointsContinuousMulEquiv R (H ⧸ I.toIdeal) (H ⧸ J.toIdeal) E
  -- Multiplication of points of the two subgroups is an open map.
  let μ : WithConv (H ⧸ I.toIdeal →ₐ[R] E) × WithConv (H ⧸ J.toIdeal →ₐ[R] E) →
      WithConv (H →ₐ[R] E) := fun p ↦ mapDomain i p.1 * mapDomain j p.2
  have hμ : IsOpenMap μ := by
    have := l.isOpenImmersion_specMap_bigCellCoordinateMap
    rw [AlgHom.toRingHom_eq_coe] at this
    have h : ofConv ∘ μ ∘ e = (fun f ↦ f.comp l.bigCellCoordinateMap) ∘ ofConv := funext fun f ↦ by
      have hf := congrArg ofConv (l.toConv_comp_bigCellCoordinateMap f.ofConv)
      simp [μ, e, i, j, I, J, ← hf]
    rw [← e.toHomeomorph.comp_isOpenMap_iff', isHomeomorph_ofConv.isOpenEmbedding.isOpenMap_iff]
    exact h ▸ (SchemePointTopology.isOpenEmbedding_comap_of_isOpenImmersion
      l.bigCellCoordinateMap).isOpenMap.comp isHomeomorph_ofConv.isOpenMap
  have hμ1 : μ 1 = 1 := by simp only [μ, Prod.fst_one, Prod.snd_one, map_one, mul_one]
  have hW' : (Set.univ : Set (WithConv (H ⧸ I.toIdeal →ₐ[R] E))) ×ˢ (mapDomain j ⁻¹' W) ∈ 𝓝 1 :=
    prod_mem_nhds (x := 1) (y := 1) univ_mem ((continuous_mapDomain _).tendsto' 1 1 (map_one _) hW)
  refine mem_of_superset (hμ1 ▸ hμ.image_mem_nhds hW') ?_
  rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
  refine Set.mul_mem_mul ?_ ⟨?_, hy⟩
  · simpa [i, I] using l.toConv_comp_mkₐ_mem_unipotent x.ofConv
  · simpa [j, J] using toConv_comp_mkₐ_mem_parabolic _ y.ofConv

end BialgHom
