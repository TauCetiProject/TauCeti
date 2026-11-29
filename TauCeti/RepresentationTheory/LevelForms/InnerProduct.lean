/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# The unweighted class-sum model of level forms

Evaluation at double coset representatives realizes the level forms as the finite ℓ² sum of
stabilizer-invariant coefficient spaces. This keeps their class-sum norm separate from the
pointwise supremum norm on functions. At a free level with an isometric coefficient action the
inner product is the usual stabilizer-weighted class pairing, with all weights one.

See B. Gross, *Algebraic modular forms*, §4, for the class pairing, and
`New.LevelPlaces.LevelForm.inner_eq_stdClassSum` in `Lib/Adelic/AutomorphicForms/PAdicGauge.lean`
of [grh-lean](https://github.com/lsernau/grh-lean), under `grh/src` at revision `72fead1`.
-/

public section

open MulOpposite TauCeti
open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G}

section Evaluation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- The ℓ² model of level forms: the dependent product of the coefficient spaces fixed by
class stabilizers, with the ℓ² structures when the class set is finite and the coefficients
are normed. -/
abbrev LevelFormsL2 := PiLp 2 fun q : DoubleCoset.Quotient (Γ : Set G) J ↦
  ↥(invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))

/-- Evaluation at the representatives identifies the level-form submodule with its ℓ² model. -/
noncomputable def levelFormsEquivL2 : ρ.levelForms Γ ≃ₗ[R] ρ.LevelFormsL2 Γ c :=
  (ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 R _).symm

/-- In the ℓ² model the component at a class is the value at its representative. -/
@[simp] theorem coe_levelFormsEquivL2_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivL2 Γ c hc f q) : M) = (f : G → M) (c q) := by
  simp only [levelFormsEquivL2, LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv,
    coe_levelFormsEquivPi_apply]

/-- A tuple in the ℓ² model reconstructs a level form with those values at the representatives. -/
@[simp] theorem levelFormsEquivL2_symm_apply_representative (v : ρ.LevelFormsL2 Γ c)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivL2 Γ c hc).symm v : G → M) (c q) = v q := by
  rw [← coe_levelFormsEquivL2_apply ρ Γ c hc, LinearEquiv.apply_symm_apply]

end Evaluation

variable {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
  [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- The inner product in the ℓ² model is the unweighted sum of coefficient inner products. -/
@[simp] theorem inner_levelFormsEquivL2 (f g : ρ.levelForms Γ) :
    ⟪ρ.levelFormsEquivL2 Γ c hc f, ρ.levelFormsEquivL2 Γ c hc g⟫_𝕜 =
      ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := by
  simp only [PiLp.inner_apply, Submodule.coe_inner, coe_levelFormsEquivL2_apply]

/-- With an inner-product-preserving action and trivial class stabilizers, the inner product
in the ℓ² model equals the stabilizer-weighted class sum. In particular its value is independent
of the representatives. -/
theorem inner_levelFormsEquivL2_eq_doubleCosetClassSum
    (hρ : ∀ (u : Jᵐᵒᵖ) (x y : M), ⟪ρ u x, ρ u y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (hfree : ∀ q, mackeySubgroup (c q) J Γ = ⊥) (f g : ρ.levelForms Γ) :
    ⟪ρ.levelFormsEquivL2 Γ c hc f, ρ.levelFormsEquivL2 Γ c hc g⟫_𝕜 = doubleCosetClassSum Γ J
      (fun x ↦ ⟪(f : G → M) x, (g : G → M) x⟫_𝕜) := by
  rw [inner_levelFormsEquivL2, doubleCosetClassSum_eq_finsum
    (fun γ hγ x ↦ by simp only [levelForms_apply_mul_left _ hγ])
    (fun u hu x ↦ by
      simpa only [levelForms_apply_mul_right f ⟨u, hu⟩ x,
        levelForms_apply_mul_right g ⟨u, hu⟩ x] using
        hρ (op (⟨u, hu⟩ : J)) ((f : G → M) x) ((g : G → M) x)) c hc]
  simp [hfree, finsum_eq_sum_of_fintype]

end Representation
