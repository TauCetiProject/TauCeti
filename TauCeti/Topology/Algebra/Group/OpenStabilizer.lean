/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Compact groups acting on finitely generated groups with open stabilizers

Let a compact group `Γ` act by automorphisms on a finitely generated group `M` such that every
element of `M` has an open stabilizer. Then `Γ` acts through a finite quotient
(`TauCeti.finite_range_toMulAut_of_isOpen_stabilizer`). The motivating example is the absolute
Galois group of a field acting on the characters of an affine group over the algebraic closure.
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

end TauCeti
