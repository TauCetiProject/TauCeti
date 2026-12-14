/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# Evaluation of level forms at a free level

When the double cosets have trivial stabilizers, the values of a level form at class
representatives are unconstrained. This realizes the level forms as a product of coefficient
spaces, which can carry the finite `L²` product when the coefficients are Hermitian.
-/

public section

open MulOpposite TauCeti

namespace Representation

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G]
variable {J : Subgroup G} (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)

/-- A trivial class stabilizer fixes every coefficient vector. -/
theorem invariants_mackeySubgroup_inv_subgroupOf_eq_top {g : G}
    (h : mackeySubgroup g J Γ = ⊥) :
    invariants (ρ.comp (MonoidHom.op ((mackeySubgroup g⁻¹ Γ J).subgroupOf J).subtype)) = ⊤ := by
  have hbot : (mackeySubgroup g⁻¹ Γ J).subgroupOf J = ⊥ := Subgroup.card_eq_one.mp (by
    rw [natCard_mackeySubgroup_inv_subgroupOf, h, Subgroup.card_bot])
  rw [eq_top_iff]
  intro m _ u
  have hu : (u.unop : J) = 1 := Subgroup.mem_bot.mp (hbot ▸ u.unop.property)
  simp [hu]

variable (c : DoubleCoset.Quotient (Γ : Set G) J → G)
variable (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
variable (hfree : ∀ q, mackeySubgroup (c q) J Γ = ⊥)

/-- At a free level, evaluation at one representative per double coset is a linear
equivalence onto the full space of coefficient-valued tuples. -/
noncomputable def levelFormsEquivFunOfFree : ρ.levelForms Γ ≃ₗ[R]
    (DoubleCoset.Quotient (Γ : Set G) J → M) :=
  (ρ.levelFormsEquivPi Γ c hc).trans (LinearEquiv.piCongrRight fun q ↦
    LinearEquiv.ofTop _ (ρ.invariants_mackeySubgroup_inv_subgroupOf_eq_top Γ (hfree q)))

/-- The equivalence reads off the values at the chosen representatives. -/
@[simp] theorem levelFormsEquivFunOfFree_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ρ.levelFormsEquivFunOfFree Γ c hc hfree f q = (f : G → M) (c q) := by
  simp [levelFormsEquivFunOfFree]

/-- Reconstruction takes the prescribed value at each chosen representative. -/
@[simp] theorem levelFormsEquivFunOfFree_symm_apply_rep
    (v : DoubleCoset.Quotient (Γ : Set G) J → M) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivFunOfFree Γ c hc hfree).symm v : G → M) (c q) = v q := by
  rw [← ρ.levelFormsEquivFunOfFree_apply Γ c hc hfree, LinearEquiv.apply_symm_apply]

/-- Reconstruction from unconstrained values satisfies the right level transformation law. -/
theorem levelFormsEquivFunOfFree_symm_apply
    (v : DoubleCoset.Quotient (Γ : Set G) J → M) (q : DoubleCoset.Quotient (Γ : Set G) J)
    {γ : G} (hγ : γ ∈ Γ) (u : J) :
    ((ρ.levelFormsEquivFunOfFree Γ c hc hfree).symm v : G → M) (γ * c q * u) = ρ (op u) (v q) := by
  rw [ρ.levelForms_apply_mul_right _ u, ρ.levelForms_apply_mul_left _ hγ,
    levelFormsEquivFunOfFree_symm_apply_rep]

end Representation
