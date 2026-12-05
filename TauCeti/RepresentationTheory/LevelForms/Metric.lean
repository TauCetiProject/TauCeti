/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.LevelForms.ClassSum

/-!
# The class-sum metric on level forms

The values of a level form at double coset representatives belong to the fixed spaces of the
respective stabilizers. Equip their product with the ℓ² metric, so that one can use the level
forms as the targets of maps into inner product spaces. At a free level this is the unweighted
class-sum inner product, independent of the representatives when the level action is unitary.

The class-sum convention is that of `New.LevelPlaces.LevelForm.inner_eq_valueCoord` in
[grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open MulOpposite TauCeti
open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G} {M : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (ρ : Representation ℂ Jᵐᵒᵖ M) (Γ : Subgroup G)
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- The ℓ² space of stabilizer-fixed coefficient values at the chosen representatives.
The product metric is used rather than the supremum metric on the ordinary product. -/
abbrev levelFormsClassSumSpace :=
  PiLp 2 fun q : DoubleCoset.Quotient (Γ : Set G) J ↦
    invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))

/-- Evaluation identifies level forms with the ℓ² product of the stabilizer-fixed spaces. -/
noncomputable def levelFormsClassSumEquiv : ρ.levelForms Γ ≃ₗ[ℂ] ρ.levelFormsClassSumSpace Γ c :=
  (ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 ℂ _).symm

/-- The class-sum model records the value of the form at each representative. -/
@[simp] theorem levelFormsClassSumEquiv_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    (ρ.levelFormsClassSumEquiv Γ c hc f q : M) = (f : G → M) (c q) :=
  coe_levelFormsEquivPi_apply c hc f q

variable [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]

/-- The inner product in the class-sum model is the unweighted sum of the coefficient inner
products at the chosen representatives. -/
theorem levelFormsClassSumEquiv_inner_sum (f g : ρ.levelForms Γ) :
    ⟪ρ.levelFormsClassSumEquiv Γ c hc f, ρ.levelFormsClassSumEquiv Γ c hc g⟫_ℂ =
      ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_ℂ := by
  simp only [PiLp.inner_apply, Submodule.coe_inner, levelFormsClassSumEquiv_apply]

/-- If the level is free and the action preserves the coefficient pairing, the metric agrees
with the representative-independent class sum of the pairing. -/
theorem levelFormsClassSumEquiv_inner_eq_doubleCosetClassSum
    (hfree : ∀ q, Nat.card (mackeySubgroup (c q) J Γ) = 1)
    (hρ : ∀ u x y, ⟪ρ (op u) x, ρ (op u) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (f g : ρ.levelForms Γ) :
    ⟪ρ.levelFormsClassSumEquiv Γ c hc f, ρ.levelFormsClassSumEquiv Γ c hc g⟫_ℂ =
      doubleCosetClassSum Γ J (fun a ↦ ⟪(f : G → M) a, (g : G → M) a⟫_ℂ) := by
  rw [levelFormsClassSumEquiv_inner_sum, ρ.doubleCosetClassSum_inner_eq_sum_inner Γ c hc hfree hρ]

end Representation
