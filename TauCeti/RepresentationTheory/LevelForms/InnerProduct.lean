/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.LevelForms.ClassSum

/-!
# The unweighted inner product of level forms

Evaluation at one representative per double coset embeds level forms into a finite `L²` product
of their coefficient spaces. At a free level with unitary coefficient action the induced
inner product is the class sum, with no stabilizer denominators. This is the free-level case
of the pairing in B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
-/

public section

open MulOpposite
open TauCeti (doubleCosetClassSum doubleCosetClassSum_eq_finsum mackeySubgroup)
open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G} {𝕜 M : Type*}
  [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
variable (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
variable [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
variable (c : DoubleCoset.Quotient (Γ : Set G) J → G)
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)

/-- The inner product obtained by summing the coefficient inner products at the chosen
representatives, without stabilizer weights. Use `InnerProductSpace.Core.toNormedAddCommGroup`
and `InnerProductSpace.ofCore` to install the associated norm and inner product locally. -/
@[instance_reducible]
noncomputable def levelFormsInnerProductCore : InnerProductSpace.Core 𝕜 (ρ.levelForms Γ) := by
  let e : ρ.levelForms Γ →ₗ[𝕜] PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) J ↦ M) :=
    (WithLp.linearEquiv 2 𝕜 _).symm.toLinearMap.comp
      (LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp (ρ.levelForms Γ).subtype)
  have he : Function.Injective e := by
    intro f g h
    exact levelForms_ext c hc fun q ↦
      congrArg (fun z : PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) J ↦ M) ↦ z q) h
  exact @InnerProductSpace.toCore 𝕜 _ _ (NormedAddCommGroup.induced _ _ e he)
    (InnerProductSpace.induced e)

/-- The inner product on level forms is the unweighted sum of the coefficient inner products. -/
@[simp] theorem inner_levelFormsInnerProductCore (f g : ρ.levelForms Γ) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
    ⟪f, g⟫_𝕜 = ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := (rfl)

/-- At a free level with unitary coefficient action, the unweighted inner product is the
representative-independent class sum of the pointwise inner products. -/
theorem inner_levelFormsInnerProductCore_eq_doubleCosetClassSum
    (hfree : ∀ q, Nat.card (mackeySubgroup (c q) J Γ) = 1)
    (hρ : ∀ u x y, ⟪ρ (op u) x, ρ (op u) y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (f g : ρ.levelForms Γ) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
    ⟪f, g⟫_𝕜 = doubleCosetClassSum Γ J (fun a ↦ ⟪(f : G → M) a, (g : G → M) a⟫_𝕜) := by
  rw [ρ.inner_levelFormsInnerProductCore Γ c hc,
    doubleCosetClassSum_eq_finsum (fun γ hγ a ↦ by simp only [levelForms_apply_mul_left _ hγ])
      (fun u hu a ↦ by
        rw [levelForms_apply_mul_right f ⟨u, hu⟩, levelForms_apply_mul_right g ⟨u, hu⟩, hρ]) c hc,
    finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

end Representation
