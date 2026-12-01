/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# The unweighted inner product on level forms

Evaluation at double coset representatives realizes level forms as a product of fixed
subspaces of the coefficient space. Equip this product with the `L²` inner product:
it sums the coefficient inner products over the classes. At free levels it is the
class-sum inner product without stabilizer denominators.
-/

public section

open TauCeti (mackeySubgroup)
open scoped InnerProductSpace

namespace Representation

section Evaluation

variable {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
  {J : Subgroup G} (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)

/-- The coefficient subspace fixed by the level stabilizer at `g`. -/
noncomputable abbrev levelFormsFixedSpace (g : G) : Submodule R M :=
  invariants (ρ.comp (MonoidHom.op ((mackeySubgroup g⁻¹ Γ J).subgroupOf J).subtype))

/-- The `L²` product of the coefficient subspaces fixed by the stabilizers of the chosen
class representatives. -/
abbrev LevelFormsPiLp := PiLp 2 fun q ↦ ↥(ρ.levelFormsFixedSpace Γ (c q))

/-- Evaluation identifies level forms with the `L²` product of their class value subspaces. -/
noncomputable def levelFormsEquivPiLp (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) :
    ρ.levelForms Γ ≃ₗ[R] ρ.LevelFormsPiLp Γ c :=
  (ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 R _).symm

/-- The component of the evaluation equivalence is the corresponding class value. -/
@[simp] theorem coe_levelFormsEquivPiLp_apply (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (f : ρ.levelForms Γ) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    (ρ.levelFormsEquivPiLp Γ c hc f q : M) = (f : G → M) (c q) := by
  rw [levelFormsEquivPiLp, LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv, PiLp.toLp_apply,
    coe_levelFormsEquivPi_apply]

/-- The inverse evaluation equivalence reconstructs a form with the prescribed class values. -/
@[simp] theorem levelFormsEquivPiLp_symm_apply_rep (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (v : ρ.LevelFormsPiLp Γ c) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivPiLp Γ c hc).symm v : G → M) (c q) = (v q : M) := by
  rw [← coe_levelFormsEquivPiLp_apply ρ Γ c hc, LinearEquiv.apply_symm_apply]

end Evaluation

variable {G 𝕜 M : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  {J : Subgroup G} (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)

/-- Pairing the evaluated forms sums the coefficient pairings over the double cosets. -/
theorem inner_levelFormsEquivPiLp [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (f g : ρ.levelForms Γ) :
    ⟪ρ.levelFormsEquivPiLp Γ c hc f, ρ.levelFormsEquivPiLp Γ c hc g⟫_𝕜 =
      ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := by
  simp [PiLp.inner_apply]

end Representation
