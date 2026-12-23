/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LevelForms.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.L2
import TauCeti.Analysis.InnerProductSpace.CoreTransport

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
noncomputable def levelFormsInnerProductCore : InnerProductSpace.Core 𝕜 (ρ.levelForms Γ) :=
  InnerProductSpace.toCore.comap (ρ.levelFormsEquivL2 Γ c hc).toLinearMap
    (ρ.levelFormsEquivL2 Γ c hc).injective

/-- For the norm from `levelFormsInnerProductCore`, evaluation is a linear isometric
equivalence onto the `ℓ²` product of the stabilizer-invariant coefficient spaces. -/
noncomputable def levelFormsLinearIsometryEquivPiLp :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ρ.levelForms Γ ≃ₗᵢ[𝕜] ρ.levelFormsL2 Γ c := by
  letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
  -- The core converts back to the pairing pulled back along `levelFormsEquivL2`.
  exact (ρ.levelFormsEquivL2 Γ c hc).isometryOfInner fun x y ↦
    (InnerProductSpace.Core.comap_inner InnerProductSpace.toCore
      (ρ.levelFormsEquivL2 Γ c hc).toLinearMap (ρ.levelFormsEquivL2 Γ c hc).injective x y).symm

/-- Forgetting the isometry recovers the linear equivalence given by evaluation. -/
@[simp] theorem levelFormsLinearIsometryEquivPiLp_toLinearEquiv :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    (ρ.levelFormsLinearIsometryEquivPiLp Γ c hc).toLinearEquiv = ρ.levelFormsEquivL2 Γ c hc := by
  let := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
  rw [levelFormsLinearIsometryEquivPiLp, LinearEquiv.isometryOfInner_toLinearEquiv]

/-- The `q`th coordinate of the isometric model is the value at the chosen representative. -/
@[simp] theorem coe_levelFormsLinearIsometryEquivPiLp_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ((ρ.levelFormsLinearIsometryEquivPiLp Γ c hc f).ofLp q : M) = (f : G → M) (c q) := by
  simp only [← LinearIsometryEquiv.coe_toLinearEquiv,
    levelFormsLinearIsometryEquivPiLp_toLinearEquiv, coe_levelFormsEquivL2_apply]

/-- The level form reconstructed from an `ℓ²` tuple takes the prescribed value at each chosen
representative. -/
@[simp] theorem levelFormsLinearIsometryEquivPiLp_symm_apply_rep
    (z : ρ.levelFormsL2 Γ c) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ((ρ.levelFormsLinearIsometryEquivPiLp Γ c hc).symm z : G → M) (c q) = (z.ofLp q : M) := by
  let := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  rw [← ρ.coe_levelFormsLinearIsometryEquivPiLp_apply Γ c hc, LinearIsometryEquiv.apply_symm_apply]

/-- The inner product on level forms is the unweighted sum of the coefficient inner products.
Not `@[simp]`: `simp` already reduces this through `InnerProductSpace.Core.comap_inner` and
`inner_levelFormsEquivL2`. -/
theorem inner_levelFormsInnerProductCore (f g : ρ.levelForms Γ) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
    ⟪f, g⟫_𝕜 = ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := by
  let := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
  rw [← (ρ.levelFormsLinearIsometryEquivPiLp Γ c hc).inner_map_map f g]
  simp only [← LinearIsometryEquiv.coe_toLinearEquiv,
    levelFormsLinearIsometryEquivPiLp_toLinearEquiv, inner_levelFormsEquivL2]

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
