/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.RepresentationTheory.Regular

/-!
# Tensor products with the regular representation

Let `G` be a group and `k` a commutative ring. For a representation `A` of `G` the map
`g ⊗ a ↦ g ⊗ g⁻¹ a` is an isomorphism of representations
`k[G] ⊗ A ≅ k[G] ⊗ A₀` (`Rep.leftRegularTensorIso`), where `A₀` is the underlying module of `A` with
the trivial action. The coinvariants of `k[G] ⊗ A` are the underlying module of `A`, naturally in
`A`, by `[g ⊗ a] ↦ g⁻¹ a` (`Rep.coinvariantsTensorLeftRegularIso`).

Separately, for any monoid `G`, linearizing the isomorphism of `G`-sets `G^{n+1} ≅ G × Gⁿ` that
splits off the first coordinate gives the isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of
representations with the diagonal actions (`Rep.diagonalSuccIsoTensorDiagonal`).

## Main definitions

* `Rep.leftRegularTensorIso`: the isomorphism `k[G] ⊗ A ≅ k[G] ⊗ A₀`.
* `Rep.diagonalSuccIsoTensorDiagonal`: the isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of
  representations with the diagonal actions.
* `Rep.coinvariantsTensorLeftRegularIso`: the isomorphism `(k[G] ⊗ A)_G ≅ A`, natural in `A`.

## Main results

* `Rep.leftRegularTensorIso_hom_hom`, `Rep.leftRegularTensorIso_inv_hom`: the underlying maps of
  `Rep.leftRegularTensorIso` and its inverse are the untwisting equivalence and its inverse.
* `Rep.leftRegularTensorIso_hom_hom_single_tmul`, `Rep.leftRegularTensorIso_inv_hom_single_tmul`:
  the values of `Rep.leftRegularTensorIso` and its inverse on pure tensors `g ⊗ a`.
* `Rep.diagonalSuccIsoTensorDiagonal_hom_hom_single`,
  `Rep.diagonalSuccIsoTensorDiagonal_inv_hom_single_tmul_single`: the values of
  `Rep.diagonalSuccIsoTensorDiagonal` and its inverse on basis elements.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Corollary 5.7.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonoidAlgebra

universe u

namespace Rep

section Monoid

variable {k G : Type u} [CommRing k] [Monoid G]

variable (k G) in
/-- The isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of representations, where `G` acts diagonally on
both sides, sending `(g₀, g₁, ..., gₙ)` to `g₀ ⊗ (g₁, ..., gₙ)`. It is the linearization of
`Action.diagonalSuccIsoTensorDiagonal`. -/
noncomputable def diagonalSuccIsoTensorDiagonal (n : ℕ) :
    diagonal k G (n + 1) ≅ leftRegular k G ⊗ diagonal k G n :=
  linearizationOfMulActionIso k G (Fin (n + 1) → G) ≪≫
    (linearization k G).mapIso (Action.diagonalSuccIsoTensorDiagonal G n) ≪≫
    (Functor.Monoidal.μIso (linearization k G) _ _).symm ≪≫
    tensorIso (linearizationOfMulActionIso k G G) (linearizationOfMulActionIso k G (Fin n → G))

/-- The inverse of `Rep.diagonalSuccIsoTensorDiagonal` sends `r g ⊗ s (g₁, ..., gₙ)` to
`rs (g, g₁, ..., gₙ)`. -/
theorem diagonalSuccIsoTensorDiagonal_inv_hom_single_tmul_single (n : ℕ) (g : G) (x : Fin n → G)
    (r s : k) :
    (diagonalSuccIsoTensorDiagonal k G n).inv.hom
      (MonoidAlgebra.single g r ⊗ₜ MonoidAlgebra.single x s) =
      MonoidAlgebra.single (Fin.cons g x) (r * s) :=
  -- `Iso.trans_inv` does not rewrite here: the source of `linearizationOfMulActionIso` is
  -- `diagonal k G (n + 1)` only up to unfolding `diagonal`. So the inverse is evaluated by
  -- definitional unfolding. The two `linearizationOfMulActionIso` factors and their tensor
  -- product are `Rep.mkIso` of `Representation.linearizeOfMulActionIso`, whose underlying map is
  -- the identity. So the inverse acts as `μ` followed by
  -- `linearizeMap (Action.diagonalSuccIsoTensorDiagonal G n).inv`, and these two maps are computed
  -- by `μ_apply_single_single` and `linearizeMap_single`.
  (congrArg (Representation.linearizeMap (Action.diagonalSuccIsoTensorDiagonal G n).inv)
    (Representation.LinearizeMonoidal.μ_apply_single_single (k := k) (X := Action.leftRegular G)
      (Y := Action.diagonal G n) g x r s)).trans (Representation.linearizeMap_single _ _ _)

/-- `Rep.diagonalSuccIsoTensorDiagonal` sends `r (g₀, g₁, ..., gₙ)` to
`r g₀ ⊗ (g₁, ..., gₙ)`. -/
theorem diagonalSuccIsoTensorDiagonal_hom_hom_single (n : ℕ) (y : Fin (n + 1) → G) (r : k) :
    (diagonalSuccIsoTensorDiagonal k G n).hom.hom (MonoidAlgebra.single y r) =
      MonoidAlgebra.single (y 0) r ⊗ₜ MonoidAlgebra.single (Fin.tail y) 1 := by
  conv_lhs => rw [← Fin.cons_self_tail y, ← mul_one r,
    ← diagonalSuccIsoTensorDiagonal_inv_hom_single_tmul_single]
  exact hom_inv_apply _ _ _ _

end Monoid

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-- **Untwisting a tensor product with the regular representation.** The isomorphism
`k[G] ⊗ A ≅ k[G] ⊗ A₀`, `g ⊗ a ↦ g ⊗ g⁻¹ a`, where `A₀` is the underlying module of `A` with the
trivial action (`Representation.leftRegularTensorEquivTrivial`). This is the linear form of
`Action.leftRegularTensorIso`. -/
noncomputable def leftRegularTensorIso :
    leftRegular k G ⊗ A ≅ leftRegular k G ⊗ trivial k G A.V :=
  mkIso A.ρ.leftRegularTensorEquivTrivial

/-- The underlying map of `Rep.leftRegularTensorIso` is the untwisting equivalence
`Representation.leftRegularTensorEquivTrivial`. -/
@[simp]
theorem leftRegularTensorIso_hom_hom :
    (leftRegularTensorIso A).hom.hom = A.ρ.leftRegularTensorEquivTrivial.toIntertwiningMap := by
  simp [leftRegularTensorIso]

/-- The underlying map of the inverse of `Rep.leftRegularTensorIso` is the inverse of the
untwisting equivalence `Representation.leftRegularTensorEquivTrivial`. -/
@[simp]
theorem leftRegularTensorIso_inv_hom :
    (leftRegularTensorIso A).inv.hom =
      A.ρ.leftRegularTensorEquivTrivial.symm.toIntertwiningMap := by
  simp [leftRegularTensorIso]

/-- `Rep.leftRegularTensorIso` sends `r g ⊗ a` to `r g ⊗ g⁻¹ a`. -/
theorem leftRegularTensorIso_hom_hom_single_tmul (g : G) (r : k) (a : A) :
    (leftRegularTensorIso A).hom.hom (MonoidAlgebra.single g r ⊗ₜ a) =
      MonoidAlgebra.single g r ⊗ₜ A.ρ g⁻¹ a := by
  simp

/-- The inverse of `Rep.leftRegularTensorIso` sends `r g ⊗ a` to `r g ⊗ g a`. -/
theorem leftRegularTensorIso_inv_hom_single_tmul (g : G) (r : k) (a : A) :
    (leftRegularTensorIso A).inv.hom (MonoidAlgebra.single g r ⊗ₜ a) =
      MonoidAlgebra.single g r ⊗ₜ A.ρ g a := by
  simp

/-! ### Coinvariants of the tensor product -/

variable (k G) in
/-- **The coinvariants of a tensor product with the regular representation** are the underlying
module: the isomorphism `(k[G] ⊗ A)_G ≅ A`, `[g ⊗ a] ↦ g⁻¹ a`, natural in the representation `A`.
It is Mathlib's `Representation.coinvariantsTprodLeftRegularLEquiv` after exchanging the tensor
factors. -/
noncomputable def coinvariantsTensorLeftRegularIso :
    (coinvariantsTensor k G).obj (leftRegular k G) ≅ forget₂ (Rep.{u} k G) (ModuleCat.{u} k) :=
  NatIso.ofComponents (fun A ↦
    (coinvariantsFunctor k G).mapIso (β_ (leftRegular k G) A) ≪≫
      (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso) fun {A B} φ ↦ by
    have h : (coinvariantsFunctor k G).map (φ ▷ leftRegular k G) ≫
          (Representation.coinvariantsTprodLeftRegularLEquiv B.ρ).toModuleIso.hom =
        (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso.hom ≫
          (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map φ := by
      refine coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦ MonoidAlgebra.lhom_ext' fun g ↦
        LinearMap.ext_ring ?_)
      refine (Representation.ofCoinvariantsTprodLeftRegular_mk_tmul_single B.ρ
        (φ.hom a) g 1).trans ?_
      refine Eq.trans ?_ (congrArg φ.hom
        (Representation.ofCoinvariantsTprodLeftRegular_mk_tmul_single A.ρ a g 1)).symm
      rw [map_smul, hom_comm_apply]
    -- Evaluate `coinvariantsTensor` on `φ`, and move `φ` across the braiding.
    simp only [Functor.postcompose₂_obj_obj_obj_map, MonoidalCategory.curriedTensor_obj_map,
      Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← h]
    rw [← Functor.map_comp_assoc, BraidedCategory.braiding_naturality_right,
      Functor.map_comp_assoc]

/-- `Rep.coinvariantsTensorLeftRegularIso` sends the class of `r g ⊗ a` to `r g⁻¹ a`. -/
-- Here and below the type of the map is spelled out in the form to which `simp` reduces it.
@[simp]
theorem coinvariantsTensorLeftRegularIso_hom_app_mk_single_tmul (g : G) (r : k) (a : A) :
    DFunLike.coe (F := ((Representation.leftRegular k G).tprod A.ρ).Coinvariants →ₗ[k] A)
      ((coinvariantsTensorLeftRegularIso k G).hom.app A).hom
      (Representation.Coinvariants.mk _ (MonoidAlgebra.single g r ⊗ₜ[k] a)) = r • A.ρ g⁻¹ a := by
  simp [coinvariantsTensorLeftRegularIso]

/-- The inverse of `Rep.coinvariantsTensorLeftRegularIso` sends `a` to the class of `1 ⊗ a`. -/
@[simp]
theorem coinvariantsTensorLeftRegularIso_inv_app_apply (a : A) :
    DFunLike.coe (F := A →ₗ[k] ((Representation.leftRegular k G).tprod A.ρ).Coinvariants)
      ((coinvariantsTensorLeftRegularIso k G).inv.app A).hom a =
      Representation.Coinvariants.mk _ (MonoidAlgebra.single (1 : G) (1 : k) ⊗ₜ[k] a) := by
  simp [coinvariantsTensorLeftRegularIso, ← SymmetricCategory.braiding_swap_eq_inv_braiding]

end Rep
