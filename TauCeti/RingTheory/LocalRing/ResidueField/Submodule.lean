/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.RingTheory.LocalRing.CovBy

/-!
# Lifting complementary subspaces of the residue space

For a finite flat submodule `L` over a commutative local ring with maximal ideal `𝔪`, a pair
of complementary subspaces of the reduction of `L` lifts to a direct sum decomposition of `L`.

## Main result

* `Submodule.exists_compl_of_isCompl_iccOrderIsoResidueSubmodule`: if `M` and `N` lie between
  `𝔪 L` and `L` and correspond to complementary subspaces, there are disjoint submodules
  `A` and `B` with sum `L` such that `M = A ⊔ 𝔪 L` and `N = B ⊔ 𝔪 L`.

## References

* `Submodule.iccOrderIsoResidueSubmodule` for the correspondence with subspaces.
* `IsLocalRing.span_eq_top_of_tmul_eq_basis` and `Module.IsLocalRing.linearIndependent_of_flat`
  for lifting a basis of the reduction.
* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), §§1.1–1.5, for the application to lattice chains.
-/

public section

open scoped TensorProduct
open IsLocalRing (maximalIdeal ResidueField)
open Module

namespace Submodule

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

/-- If the reductions of `M` and `N` in the interval from `𝔪 L` to a finite flat `L` are
complementary, then `L` is the direct sum of submodules contained in `M` and `N` respectively. -/
private theorem exists_compl_le_of_isCompl_iccOrderIsoResidueSubmodule
    (L : Submodule R V) [Module.Finite R L] [Module.Flat R L]
    (M N : Set.Icc (maximalIdeal R • L) L)
    (h : IsCompl (iccOrderIsoResidueSubmodule L M) (iccOrderIsoResidueSubmodule L N)) :
    ∃ A B : Submodule R V, Disjoint A B ∧ A ⊔ B = L ∧ A ≤ M.val ∧ B ≤ N.val := by
  -- Both inclusions use the two parts of the same lifted basis.
  let U := iccOrderIsoResidueSubmodule L M
  let W := iccOrderIsoResidueSubmodule L N
  let bU := Basis.ofVectorSpace (ResidueField R) U
  let bW := Basis.ofVectorSpace (ResidueField R) W
  let b := (bU.prod bW).map (prodEquivOfIsCompl U W h)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective (R := R) (S := ResidueField R)
    (M := ↥L) _root_.IsLocalRing.residue_surjective).comp_left b
  have hv' : TensorProduct.mk R (ResidueField R) ↥L 1 ∘ v = b := hv
  have hli : LinearIndependent R v :=
    Module.IsLocalRing.linearIndependent_of_flat v (by
      rw [hv']
      exact b.linearIndependent)
  have hspan := _root_.IsLocalRing.span_eq_top_of_tmul_eq_basis v b (congrFun hv')
  have hc := hli.isCompl_span_image hspan Set.isCompl_range_inl_range_inr
  refine ⟨_, _, disjoint_map L.subtype_injective hc.disjoint, ?_, ?_, ?_⟩
  · rw [← Submodule.map_sup, hc.sup_eq_top, map_subtype_top]
  · rw [Submodule.map_span_le, ← Set.range_comp, Set.forall_mem_range]
    intro i
    rw [Function.comp_apply]
    apply (one_tmul_mem_iccOrderIsoResidueSubmodule_iff M _).mp
    have hvi : (1 : ResidueField R) ⊗ₜ[R] v (Sum.inl i) = b (Sum.inl i) := congrFun hv' _
    rw [hvi]
    simp only [b, Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst,
      Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    exact (bU i).property
  · rw [Submodule.map_span_le, ← Set.range_comp, Set.forall_mem_range]
    intro i
    rw [Function.comp_apply]
    apply (one_tmul_mem_iccOrderIsoResidueSubmodule_iff N _).mp
    have hvi : (1 : ResidueField R) ⊗ₜ[R] v (Sum.inr i) = b (Sum.inr i) := congrFun hv' _
    rw [hvi]
    simp only [b, Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst,
      Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    exact (bW i).property

/-- Let `L` be a finite flat submodule over a commutative local ring with maximal ideal `𝔪`.
If `M` and `N` lie between `𝔪 L` and `L` and correspond to complementary residue subspaces,
then `L` is the direct sum of two submodules whose sums with `𝔪 L` are `M` and `N` respectively. -/
theorem exists_compl_of_isCompl_iccOrderIsoResidueSubmodule
    (L : Submodule R V) [Module.Finite R L] [Module.Flat R L]
    (M N : Set.Icc (maximalIdeal R • L) L)
    (h : IsCompl (iccOrderIsoResidueSubmodule L M) (iccOrderIsoResidueSubmodule L N)) :
    ∃ A B : Submodule R V, Disjoint A B ∧ A ⊔ B = L ∧
      M.val = A ⊔ maximalIdeal R • L ∧ N.val = B ⊔ maximalIdeal R • L := by
  obtain ⟨A, B, hd, hs, hA, hB⟩ := exists_compl_le_of_isCompl_iccOrderIsoResidueSubmodule L M N h
  have : Fact (maximalIdeal R • L ≤ L) := ⟨smul_le_right⟩
  have hmn := (Set.Icc.isCompl_iff.mp ((iccOrderIsoResidueSubmodule L).isCompl_iff.mpr h)).1
  refine ⟨A, B, hd, hs, ?_, ?_⟩
  · exact (eq_of_le_of_inf_le_of_le_sup (z := N.val) (sup_le hA M.property.1)
      (hmn.le.trans le_sup_right)
      (M.property.2.trans (hs.ge.trans (sup_le_sup le_sup_left hB)))).symm
  · rw [inf_comm] at hmn
    rw [sup_comm] at hs
    exact (eq_of_le_of_inf_le_of_le_sup (z := M.val) (sup_le hB N.property.1)
      (hmn.le.trans le_sup_right)
      (N.property.2.trans (hs.ge.trans (sup_le_sup le_sup_left hA)))).symm

end Submodule
