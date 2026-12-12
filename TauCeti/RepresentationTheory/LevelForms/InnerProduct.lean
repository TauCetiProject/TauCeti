/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.L2

/-!
# The unweighted inner product of level forms

Evaluation at one representative per double coset identifies level forms with the finite `ℓ²`
product of their stabilizer-invariant coefficient spaces. At a free level with unitary coefficient
action the induced inner product is the class sum, with no stabilizer denominators. This is the
free-level case of the pairing in B. Gross, *Algebraic modular forms*, Israel J. Math. 113
(1999), §§4–6.
-/

public section

open MulOpposite
open TauCeti (doubleCosetClassSum mackeySubgroup)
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
  let e := ρ.levelFormsEquivL2 Γ c hc
  exact @InnerProductSpace.toCore 𝕜 _ _ (NormedAddCommGroup.induced _ _ e.toLinearMap e.injective)
    (InnerProductSpace.induced e.toLinearMap)

/-- The inner product on level forms is the unweighted sum of the coefficient inner products. -/
@[simp] theorem inner_levelFormsInnerProductCore (f g : ρ.levelForms Γ) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
    ⟪f, g⟫_𝕜 = ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := by
  -- The core conversions preserve the pairing pulled back along `levelFormsEquivL2`.
  unfold levelFormsInnerProductCore
  exact ρ.inner_levelFormsEquivL2 Γ c hc f g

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
    ρ.doubleCosetClassSum_inner_eq_finsum Γ c hc hρ, finsum_eq_sum_of_fintype]
  simp only [hfree, Nat.cast_one, inv_one, one_smul]

end Representation
