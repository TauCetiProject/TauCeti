/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Nonsingular

import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The index of the Cartan block for moved simple modules

Let `k` be a field and `G` a finite group. For a central element `a` of the group algebra `k[G]`,
consider the diagonal block of the Cartan matrix on the simple modules on which `a` does not act
as the identity. Multiplication by `|G|` on the simple-class coordinates lands in the column image
of this block. The index of that image divides `|G|` raised to the number of these simple classes.
In particular, the column image has finite index in the group of integer vectors on these classes.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Theorem 35,
  for nonsingularity of the full Cartan matrix.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty Matrix
open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v

variable {k G : Type u} [Field k] [Group G] [Finite G]
variable {I : Type v} [Fintype I]
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
variable (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable (a : k[G]) (ha : a ∈ Set.center k[G])
variable (π : ∀ j : I, (P j).obj →ₗ[k[G]] (S j).obj)
variable (hπ : ∀ j, Function.Surjective (π j))

include π hπ ha in
open Classical in
/-- Multiplication by the group order takes every integer vector indexed by the moved simple
modules into the column image of their Cartan block. -/
theorem natCard_nsmul_mem_range_cartanZBlock (x : {j // IsIrrZ a (S j).obj} → ℤ) :
    Nat.card G • x ∈ LinearMap.range
      (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).mulVecLin := by
  classical
  let xFull : I → ℤ := fun i ↦ if hi : IsIrrZ a (S i).obj then x ⟨i, hi⟩ else 0
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  obtain ⟨y, hy⟩ := natCard_nsmul_mem_range_cartanMap (bS.equivFun.symm xFull)
  have hfull :
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive *ᵥ bP.equivFun y =
        Nat.card G • xFull := by
    rw [cartanMatrix_eq_toMatrix]
    calc
      _ = bS.equivFun (cartanMap k[G] y) := by
        simpa only [bP, bS, Module.Basis.equivFun_apply, AddMonoidHom.coe_toIntLinearMap] using
          LinearMap.toMatrix_mulVec_repr bP bS (cartanMap k[G]).toIntLinearMap y
      _ = _ := by rw [hy, map_nsmul, LinearEquiv.apply_symm_apply]
  refine LinearMap.mem_range.mpr ⟨fun j ↦ bP.equivFun y j, funext fun i ↦ ?_⟩
  have hrow := congrFun hfull i.val
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply] at hrow
  rw [show xFull i.val = x i from dite_eq_left i.property] at hrow
  have hzero (j : {j // ¬ IsIrrZ a (S j).obj}) :
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j.val = 0 := by
    rw [cartanMatrix_apply, jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ a P S
      hind π hπ ha i.val j.val i.property j.property, Nat.cast_zero]
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, ← hrow]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ IsIrrZ a (S j).obj)]
  simp only [cartanZBlock_apply, hzero, zero_mul, Finset.sum_const_zero, add_zero]

include π hπ ha in
open Classical in
/-- The order of the quotient by the Cartan block's integer column image divides `|G|` raised
to the number of moved simple classes. -/
theorem natCard_quotient_range_cartanZBlock_dvd :
    Nat.card (({j // IsIrrZ a (S j).obj} → ℤ) ⧸ LinearMap.range
      (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).mulVecLin) ∣
      Nat.card G ^ Fintype.card {j // IsIrrZ a (S j).obj} := by
  let J := {j // IsIrrZ a (S j).obj}
  let C := cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let b := Pi.basisFun ℤ J
  let L : Submodule ℤ (J → ℤ) := Submodule.span ℤ (Set.range fun j ↦ Nat.card G • b j)
  have hL : L ≤ LinearMap.range C.mulVecLin := Submodule.span_le.2 <| Set.range_subset_iff.mpr
    fun j ↦ natCard_nsmul_mem_range_cartanZBlock P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive a ha π hπ (b j)
  have hcard : Nat.card ((J → ℤ) ⧸ L) = Nat.card G ^ Fintype.card J := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      b.card_quotient_span_range_nsmul (fun _ ↦ Nat.card G)
  rw [← hcard]
  exact AddSubgroup.card_dvd_of_surjective (f := (Submodule.factor hL).toAddMonoidHom)
    (Submodule.factor_surjective hL)

end TauCeti
