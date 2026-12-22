/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Necessity.Vectors
public import TauCeti.RepresentationTheory.Species.Tensor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry

/-!
# Indecomposables with one-dimensional sink

A finite-dimensional subspace of the left dual of an arrow gives a representation
by evaluation. Its endomorphisms are determined by their component at the sink.
Counting these representations by source dimension and adding the source simple
bounds the left rank of the left dual without assuming it finite.

This is the backward direction of the dualization argument in Dowbor, Ringel and
Simson, *Hereditary artinian rings of finite representation type*, Proposition 1, p. 233.
-/

public section

open CategoryTheory Comma

universe u

namespace TauCeti.Species.Arrow

open BalancedTensorProduct

variable {M : Arrow.{u}}

attribute [local instance 100] OppositeDual.homModule BalancedTensorProduct.leftModule

/-- An embedding into the left dual gives an indecomposable by evaluation. -/
theorem indecomposable_of_injective_leftDual (h : M.FiniteLeft)
    {V : FGModuleCat.{u} M.right} (i : V →ₗ[M.right] M.leftDual.carrier)
    (hi : Function.Injective i) :
    Indecomposable (⟨V, FGModuleCat.of M.left M.left, ConcreteCategory.ofHom
      (uncurryEquiv ℤ M.right M.left M.carrier V M.left i)⟩ :
        Comma (M.tensorFunctor h) (𝟭 _)) := by
  apply indecomposable_of_map_comp_injective
  intro f g he
  refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ hi (LinearMap.ext fun m ↦ ?_))
  have he' := congrArg (fun a ↦ a.hom.hom (tmul ℤ M.right m x)) he
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, tensorFunctor_map_tmul] at he'
  -- Expose the linear map bundled by ConcreteCategory.ofHom before evaluating it.
  change uncurryEquiv ℤ M.right M.left M.carrier V M.left i (tmul ℤ M.right m (f.hom.hom x)) =
    uncurryEquiv ℤ M.right M.left M.carrier V M.left i (tmul ℤ M.right m (g.hom.hom x)) at he'
  simpa only [uncurryEquiv_tmul] using he'

/-- Every natural number up to the left rank of the left dual occurs as the
source dimension of an indecomposable with one-dimensional sink. -/
theorem mem_indecomposableVectors_of_le_rank_leftDual (h : M.FiniteLeft) {n : ℕ}
    (hn : n ≤ Module.rank M.leftDual.left M.leftDual.carrier) :
    ((n : ℤ), 1) ∈ indecomposableVectors (M.tensorFunctor h) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hn
  let V := FGModuleCat.of M.right (Fin n → M.right)
  exact mem_indecomposableVectors_iff.mpr ⟨_, indecomposable_of_injective_leftDual h (V := V)
    (Fintype.linearCombination M.right v) hv.fintypeLinearCombination_injective,
    by simp [Prod.ext_iff, V]⟩

/-- Count the dimensions from zero through `n` and the source simple separately. -/
theorem add_two_le_ncard_indecomposableVectors_of_le_rank_leftDual (h : M.FiniteLeft)
    (hf : (indecomposableVectors (M.tensorFunctor h)).Finite) {n : ℕ}
    (hn : n ≤ Module.rank M.leftDual.left M.leftDual.carrier) :
    n + 2 ≤ (indecomposableVectors (M.tensorFunctor h)).ncard := by
  let F := M.tensorFunctor h
  let v : Option (Fin (n + 1)) → indecomposableVectors F
    | none => ⟨(1, 0), source_mem_indecomposableVectors F⟩
    | some i => ⟨(i.val, 1), mem_indecomposableVectors_of_le_rank_leftDual h
        ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hn)⟩
  have hinj : Function.Injective v := by
    intro i j hij
    cases i <;> cases j <;> simp_all [v, Fin.val_inj]
  let := hf.to_subtype
  simpa only [Nat.card_eq_fintype_card (α := Option (Fin (n + 1))), Fintype.card_option,
    Fintype.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective v hinj

/-- Finitely many indecomposable dimension vectors force the left dual to be
finite over its left division ring, even without a common central field. -/
theorem finiteLeft_leftDual_of_finite_indecomposableVectors (h : M.FiniteLeft)
    (hf : (indecomposableVectors (M.tensorFunctor h)).Finite) : M.leftDual.FiniteLeft := by
  apply M.leftDual.finiteLeft_def.mpr
  apply Module.finite_of_rank_lt_nat (n := (indecomposableVectors (M.tensorFunctor h)).ncard)
  by_contra! hle
  have := add_two_le_ncard_indecomposableVectors_of_le_rank_leftDual h hf hle
  omega

end TauCeti.Species.Arrow
