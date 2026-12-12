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
of their coefficient spaces. Its image is exactly the product of the stabilizer-fixed subspaces,
which gives a linear isometric coordinate model. At a free level with unitary coefficient action
the induced inner product is the class sum, with no stabilizer denominators. This is the
free-level case of the pairing in B. Gross, *Algebraic modular forms*, Israel J. Math. 113
(1999), §§4–6.
-/

public section

open MulOpposite
open TauCeti (doubleCosetClassSum mackeySubgroup)
open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G}

private theorem coe_levelFormsEquivPi_trans_withLp_apply {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (ρ : Representation R Jᵐᵒᵖ V) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G)
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    (((ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 R _).symm) f q : V) =
      (f : G → V) (c q) := by
  rw [LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv, PiLp.toLp_apply,
    coe_levelFormsEquivPi_apply]

variable {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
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
    ⟪f, g⟫_𝕜 = ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 :=
  -- The core conversions preserve the induced pairing definitionally. The `PiLp` pairing
  -- is the sum of the coordinate pairings, and the evaluation map has coordinates `f (c q)`.
  (rfl)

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

/-- For the norm from `levelFormsInnerProductCore`, evaluation is a linear isometric equivalence
onto the `L²` product of the stabilizer-fixed coefficient spaces. In particular every tuple of
fixed values extends to a level form, without any freeness or unitarity assumption. -/
noncomputable def levelFormsLinearIsometryEquivPiLp :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ρ.levelForms Γ ≃ₗᵢ[𝕜] PiLp 2 (fun q ↦
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))) := by
  letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (ρ.levelFormsInnerProductCore Γ c hc).toCore
  refine ((ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 𝕜 _).symm).isometryOfInner
    fun f g ↦ ?_
  rw [ρ.inner_levelFormsInnerProductCore Γ c hc]
  simp only [PiLp.inner_apply, Submodule.coe_inner, coe_levelFormsEquivPi_trans_withLp_apply]

/-- The `q`th coordinate of the isometric model is the value at the chosen representative. -/
@[simp] theorem coe_levelFormsLinearIsometryEquivPiLp_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    (ρ.levelFormsLinearIsometryEquivPiLp Γ c hc f q : M) = (f : G → M) (c q) := by
  simp only [levelFormsLinearIsometryEquivPiLp, LinearEquiv.coe_isometryOfInner,
    coe_levelFormsEquivPi_trans_withLp_apply]

/-- The reconstructed level form takes the prescribed value at each chosen representative. -/
@[simp] theorem levelFormsLinearIsometryEquivPiLp_symm_apply_rep
    (m : PiLp 2 (fun q ↦
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))))
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ((ρ.levelFormsLinearIsometryEquivPiLp Γ c hc).symm m : G → M) (c q) = (m q : M) := by
  let := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
  rw [← ρ.coe_levelFormsLinearIsometryEquivPiLp_apply Γ c hc, LinearIsometryEquiv.apply_symm_apply]

/-- The level form reconstructed from an `L²` tuple `m` takes the value `ρ (op u) (m q)`
at `γ * c q * u` for `γ ∈ Γ` and `u ∈ J`. -/
theorem levelFormsLinearIsometryEquivPiLp_symm_apply
    (m : PiLp 2 (fun q ↦
      invariants (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))))
    (q : DoubleCoset.Quotient (Γ : Set G) J) {γ : G} (hγ : γ ∈ Γ) (u : J) :
    letI := (ρ.levelFormsInnerProductCore Γ c hc).toNormedAddCommGroup
    ((ρ.levelFormsLinearIsometryEquivPiLp Γ c hc).symm m : G → M) (γ * c q * u) =
      ρ (op u) (m q) := by
  rw [levelForms_apply_mul_right, levelForms_apply_mul_left _ hγ,
    levelFormsLinearIsometryEquivPiLp_symm_apply_rep]

end Representation
