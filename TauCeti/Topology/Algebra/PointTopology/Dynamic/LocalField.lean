/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.RingTheory.RingHom.Etale
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Topology.Algebra.PointTopology.Smooth.LocalField

/-!
# The big cell of a cocharacter over a local field

Let `G` be a smooth affine group over a ring `R`, `λ` a cocharacter of `G`, and `E` an `R`-algebra
which is a nonarchimedean local field. Multiplication `U(λ) × P(-λ) → G` is étale, so it is open on
`E`-points. Hence the product of `U(λ)(E)` and a neighbourhood of `1` in `P(-λ)(E)` is a
neighbourhood of `1` in `G(E)`.

## Main results

* `BialgHom.unipotent_mul_parabolic_inter_mem_nhds_one`: for smooth `G` and a nonarchimedean local
  field `E`, the products of points of `U(λ)(E)` and points of `P(-λ)(E)` close to `1` form a
  neighbourhood of `1`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open Filter TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology WithConv
open scoped Pointwise TensorProduct

namespace BialgHom

/-- **The big cell is a neighbourhood of the identity.** Let `λ` be a cocharacter of a smooth affine
group over a ring `R`, and `E` an `R`-algebra which is a nonarchimedean local field. The products of
a point of `U(λ)(E)` and a point of `P(-λ)(E)` close to `1` form a neighbourhood of `1` in
`G(E)`. -/
theorem unipotent_mul_parabolic_inter_mem_nhds_one {R H E : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Algebra.Smooth R H] [Field E] [Algebra R E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (l : H →ₐc[R] LaurentPolynomial R)
    {W : Set (WithConv (H →ₐ[R] E))} (hW : W ∈ 𝓝 1) :
    (unipotent E l : Set (WithConv (H →ₐ[R] E))) *
      ((parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) ∩ W) ∈ 𝓝 1 := by
  have hopen : IsOpenMap fun f : _ →ₐ[R] E ↦ f.comp l.bigCellCoordinateMap :=
    l.bigCellCoordinateMap.isOpenMap_comap_of_smooth_of_isNonarchimedeanLocalField
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 l.etale_bigCellCoordinateMap).2
  let I := l.unipotentDefiningHopfIdeal.toIdeal
  let J := (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let f₀ : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] E := (Algebra.ofId R E).comp (Bialgebra.counitAlgHom R _)
  have h₁ : toConv ((f₀.comp Algebra.TensorProduct.includeLeft).comp
      (Ideal.Quotient.mkₐ R I)) = 1 := by
    ext h
    simp [f₀]
  have h₂ : toConv ((f₀.comp Algebra.TensorProduct.includeRight).comp
      (Ideal.Quotient.mkₐ R J)) = 1 := by
    ext h
    simp [f₀]
  have hf₀ : toConv (f₀.comp l.bigCellCoordinateMap) = 1 := by
    rw [toConv_comp_bigCellCoordinateMap, h₁, h₂, one_mul]
  have hcont : Continuous fun f : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] E ↦
      toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R J)) :=
    continuous_withConv_iff.2 fun h ↦ continuous_eval _
  have hO := hopen.image_mem_nhds (hcont.continuousAt.preimage_mem_nhds (h₂.symm ▸ hW))
  rw [← ofConv_toConv (f₀.comp _), hf₀] at hO
  refine mem_of_superset (isHomeomorph_ofConv.continuous.continuousAt.preimage_mem_nhds hO) ?_
  rintro g ⟨f, hf, hfg⟩
  obtain rfl : toConv (f.comp l.bigCellCoordinateMap) = g :=
    (congrArg toConv hfg).trans (toConv_ofConv g)
  exact ⟨_, l.toConv_comp_mkₐ_mem_unipotent _, _, ⟨toConv_comp_mkₐ_mem_parabolic _ _, hf⟩,
    (l.toConv_comp_bigCellCoordinateMap f).symm⟩

end BialgHom
