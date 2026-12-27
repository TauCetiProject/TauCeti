/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Compact groups acting on finitely generated groups with open stabilizers

Let a compact group `Γ` act by automorphisms on a finitely generated group `M` such that every
element of `M` has an open stabilizer. Then `Γ` acts through a finite quotient
(`TauCeti.finite_range_toMulAut_of_isOpen_stabilizer`). When `M` is commutative, the product over
the finite image of `Γ` is a norm homomorphism from `M` to its fixed points
(`TauCeti.exists_norm_of_finite_range_toMulAut`). The motivating example is the absolute Galois
group of a field acting on the characters of an affine group over the algebraic closure.
-/

public section

namespace TauCeti

/-- **A compact group acting on a finitely generated group with open stabilizers acts through a
finite quotient.** -/
theorem finite_range_toMulAut_of_isOpen_stabilizer {Γ M : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [Group M] [Group.FG M] [MulDistribMulAction Γ M]
    (h : ∀ m : M, IsOpen (MulAction.stabilizer Γ m : Set Γ)) :
    Finite (MulDistribMulAction.toMulAut Γ M).range := by
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG (G := M)
  have hopen : IsOpen ((⨅ m ∈ S, MulAction.stabilizer Γ m : Subgroup Γ) : Set Γ) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun m _ ↦ h m
  have hle : (⨅ m ∈ S, MulAction.stabilizer Γ m) ≤ (MulDistribMulAction.toMulAut Γ M).ker := by
    intro σ hσ
    have hσ' (m) (hm : m ∈ S) : σ • m = m := by
      simpa only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] using
        (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ m) hm)
    refine MonoidHom.mem_ker.2 (MulEquiv.toMonoidHom_injective ?_)
    exact MonoidHom.eq_of_eqOn_dense hS fun m hm ↦ hσ' m hm
  have := (MulDistribMulAction.toMulAut Γ M).ker.quotient_finite_of_isOpen
    (Subgroup.isOpen_mono hle hopen)
  exact .of_equiv _ (QuotientGroup.quotientKerEquivRange (MulDistribMulAction.toMulAut Γ M)).toEquiv

/-- **The norm of an action through a finite group.** If `Γ` acts on a commutative group `M` through
a finite group of automorphisms, there is an endomorphism `N` of `M`, the product over these
automorphisms, whose values are fixed by `Γ`, which is constant on the orbits of `Γ`, and which is
a positive power on the fixed points. -/
theorem exists_norm_of_finite_range_toMulAut (Γ M : Type*) [Group Γ] [CommGroup M]
    [MulDistribMulAction Γ M] [Finite (MulDistribMulAction.toMulAut Γ M).range] :
    ∃ (N : M →* M) (n : ℕ), 0 < n ∧ (∀ (σ : Γ) (m : M), σ • N m = N m) ∧
      (∀ (σ : Γ) (m : M), N (σ • m) = N m) ∧ ∀ m : M, (∀ σ : Γ, σ • m = m) → N m = m ^ n := by
  have := Fintype.ofFinite (MulDistribMulAction.toMulAut Γ M).range
  let N : M →* M := ∏ φ : (MulDistribMulAction.toMulAut Γ M).range, φ.val.toMonoidHom
  have hN (m : M) : N m = ∏ φ : (MulDistribMulAction.toMulAut Γ M).range, φ.val m := by
    simp only [N, prod_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine ⟨N, Fintype.card (MulDistribMulAction.toMulAut Γ M).range, Fintype.card_pos,
    fun σ m ↦ ?_, fun σ m ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hN, Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨_, σ, rfl⟩) _ _ fun φ ↦ rfl
  · rw [hN, hN]
    exact Fintype.prod_equiv (Equiv.mulRight ⟨_, σ, rfl⟩) _ _ fun φ ↦ rfl
  · rw [hN, Finset.prod_congr rfl, Finset.prod_const, Finset.card_univ]
    rintro ⟨_, σ, rfl⟩ -
    exact hm σ

end TauCeti
