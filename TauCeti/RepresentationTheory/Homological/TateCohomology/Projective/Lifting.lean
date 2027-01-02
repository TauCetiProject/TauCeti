/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Invariants

/-!
# Tate cohomology classes come from projective coefficients

Let `G` be a finite group and `k` a commutative ring. Every Tate cohomology class of a
representation `A` of `G` over `k` is the image of a class of a representation `M` whose underlying
module is projective over `k`, under a morphism `M ⟶ A`. In degree zero `M` is the trivial
representation `k`, and the other degrees follow by dimension shifting, since both dimension shifts
preserve projectivity over `k`.

This reduces a natural statement about Tate classes to coefficients `M` for which morphisms
`M ⟶ S.X₃` lift `k`-linearly along a short exact sequence `S`.

## Main statements

* `TauCeti.TateCohomology.exists_projective_map_eq`: every Tate cohomology class is the image of a
  class of a representation that is projective over `k`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
-/

public section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- The step from degree `p + 1` to degree `p` in the proof of `exists_projective_map_eq`. -/
private theorem exists_projective_map_eq_of_add_one {p : ℤ}
    (ih : ∀ (A : Rep k G) (x : tateCohomology A (p + 1)),
      ∃ (M : Rep k G) (_ : Module.Projective k M.V) (m : M ⟶ A) (y : tateCohomology M (p + 1)),
        (tateCohomologyFunctor (p + 1)).map m y = x)
    (A : Rep k G) (x : tateCohomology A p) :
    ∃ (M : Rep k G) (_ : Module.Projective k M.V) (m : M ⟶ A) (y : tateCohomology M p),
      (tateCohomologyFunctor p).map m y = x := by
  -- The class `δ x` for the downward dimension-shifting sequence of `A` comes from some `M`. Extend
  -- `M ⟶ Ind_⊥^G A` to the upward dimension-shifting sequence of `M`.
  have hS := dimensionShiftDownSES_shortExact A
  obtain ⟨M, hM, m, y, hy⟩ := ih _ (_root_.TateCohomology.δ hS p x)
  have hD := dimensionShiftUpSES_shortExact M
  obtain ⟨z, rfl⟩ := (δ_bijective_of_isZero_X₂ hD p (isZero_coindBot M.V p)
    (isZero_coindBot M.V (p + 1))).2 y
  obtain ⟨τ₂, c₁⟩ := exists_coindBotUnit_comp_eq (m ≫ dimensionShiftDownι A)
  have := hD.epi_g
  have c₀ : coindBotUnit M ≫ τ₂ ≫ indBotCounit A = 0 := by
    rw [← Category.assoc, c₁, Category.assoc, dimensionShiftDownι_comp_indBotCounit, comp_zero]
  let τ₃ : dimensionShiftUp M ⟶ A := hD.exact.desc (τ₂ ≫ indBotCounit A) c₀
  have c₂ : dimensionShiftUpπ M ≫ τ₃ = τ₂ ≫ indBotCounit A := hD.exact.g_desc _ _
  refine ⟨dimensionShiftUp M, inferInstance, τ₃, z, ?_⟩
  apply (δ_bijective_of_isZero_X₂ hS p (isZero_indBot A.V p) (isZero_indBot A.V (p + 1))).1
  have h := ConcreteCategory.congr_hom
    (_root_.TateCohomology.δ_naturality hD hS ⟨m, τ₂, τ₃, c₁.symm, c₂.symm⟩ p) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  exact h.symm.trans hy

/-- Every Tate cohomology class is the image of a class of a representation that is projective
over `k`. -/
theorem exists_projective_map_eq (p : ℤ) (A : Rep k G) (x : tateCohomology A p) :
    ∃ (M : Rep k G) (_ : Module.Projective k M.V) (m : M ⟶ A) (y : tateCohomology M p),
      (tateCohomologyFunctor p).map m y = x := by
  induction p using Int.induction_on generalizing A with
  | zero =>
    -- The class of an invariant `a` is the image of the class of `1` under `k ⟶ A`, `1 ↦ a`.
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (H0π A)).1 inferInstance x
    -- The underlying module of `Rep.trivial k G k` is `k` by definition.
    refine ⟨Rep.trivial k G k, inferInstanceAs (Module.Projective k k),
      (trivialHomEquivInvariants A).symm a, trivialOne (k := k) (G := G) k, ?_⟩
    rw [trivialOne_def, H0π_comp_tateCohomologyFunctor_map_apply]
    exact congrArg (H0π A) (Subtype.ext
      ((trivialHomEquivInvariants_symm_apply_hom A a 1).trans (one_smul k a.val)))
  | succ i ih =>
    -- Write `x = δ x'` for the upward dimension-shifting sequence of `A`, and lift `M ⟶ A'`.
    have hS := dimensionShiftUpSES_shortExact A
    obtain ⟨x', rfl⟩ := (δ_bijective_of_isZero_X₂ hS i (isZero_coindBot A.V i)
      (isZero_coindBot A.V (i + 1))).2 x
    obtain ⟨M, hM, m, y, rfl⟩ := ih _ x'
    have hD := dimensionShiftDownSES_shortExact M
    obtain ⟨Φ, rfl⟩ := hS.exists_dimensionShiftDownSES_hom_τ₃_eq m
    refine ⟨dimensionShiftDown M, inferInstance, Φ.τ₁, _root_.TateCohomology.δ hD i y, ?_⟩
    have h := ConcreteCategory.congr_hom (_root_.TateCohomology.δ_naturality hD hS Φ i) y
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    exact h
  | pred i ih =>
    rw [show -(i : ℤ) = -(i : ℤ) - 1 + 1 by ring] at ih
    exact exists_projective_map_eq_of_add_one ih A x

end TauCeti.TateCohomology
