/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

/-!
# Continuous sections of a semidirect product

A lift of a continuous homomorphism `η : Γ →ₜ* Q` to `H ⋊[β] Q` amounts to a continuous
crossed cocycle for the pullback action. The topology on the semidirect product is the
product topology, so the prescribed second coordinate is already continuous.

In the application to L-groups [Buzzard–Gee, arXiv:1009.0785, §§2.1, 3.2], `H` is the
group of points of the dual group and `Γ` is an absolute Galois group. Taking `η` to be
the identity gives continuous sections. For a finite Galois form one takes `η` to be
the quotient map. In the split case the cocycle is an ordinary homomorphism.
-/

public section

noncomputable section

open TauCeti

namespace SemidirectProduct

variable {H : Type*} [Group H] [TopologicalSpace H]

section Lift

variable {Γ Q : Type*} [Monoid Γ] [Group Q] [TopologicalSpace Γ] [TopologicalSpace Q]

/-- A continuous homomorphism whose composite with the projection equals η. -/
abbrev ContinuousLift (β : Q →* MulAut H) (η : Γ →ₜ* Q) :=
  {s : Γ →ₜ* (H ⋊[β] Q) // rightHom.comp s.toMonoidHom = η.toMonoidHom}

/-- The first coordinate of a lift is a continuous crossed cocycle and
determines the entire homomorphism. -/
def ContinuousLift.equiv (β : Q →* MulAut H) (η : Γ →ₜ* Q) :
    {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c} ≃ ContinuousLift β η where
  toFun c :=
    ⟨⟨(CrossedCocycle.semidirectHomEquiv c.val).val, by
        rw [CrossedCocycle.coe_semidirectHomEquiv_apply]
        exact SemidirectProduct.continuous_iff.mpr
          ⟨c.property.congr fun g ↦ (c.val.left_toSemidirectHom g).symm,
            η.continuous.congr fun g ↦ (c.val.right_toSemidirectHom g).symm⟩⟩,
      (CrossedCocycle.semidirectHomEquiv c.val).property⟩
  invFun s :=
    ⟨CrossedCocycle.semidirectHomEquiv.symm ⟨s.val.toMonoidHom, s.property⟩, by
      rw [CrossedCocycle.semidirectHomEquiv_symm_apply]
      exact (SemidirectProduct.continuous_iff.mp s.val.continuous).1.congr fun g ↦
        (CrossedCocycle.ofSemidirectHom_apply _ _ g).symm⟩
  left_inv c := Subtype.ext (CrossedCocycle.semidirectHomEquiv.symm_apply_apply c.val)
  right_inv s := Subtype.ext (ContinuousMonoidHom.toMonoidHom_injective
    (congrArg Subtype.val (CrossedCocycle.semidirectHomEquiv.apply_symm_apply
      ⟨s.val.toMonoidHom, s.property⟩)))

variable {β : Q →* MulAut H} {η : Γ →ₜ* Q}

@[simp] theorem ContinuousLift.right_apply (s : ContinuousLift β η) (g : Γ) :
    (s.val g).right = η g :=
  DFunLike.congr_fun s.property g

@[simp] theorem ContinuousLift.equiv_apply_left
    (c : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c}) (g : Γ) :
    ((ContinuousLift.equiv β η c).val g).left = c.val g :=
  (congrArg SemidirectProduct.left
    (DFunLike.congr_fun (CrossedCocycle.coe_semidirectHomEquiv_apply c.val) g)).trans
    (c.val.left_toSemidirectHom g)

@[simp] theorem ContinuousLift.equiv_symm_apply (s : ContinuousLift β η) (g : Γ) :
    ((ContinuousLift.equiv β η).symm s).val g = (s.val g).left :=
  (DFunLike.congr_fun (CrossedCocycle.semidirectHomEquiv_symm_apply
    ⟨s.val.toMonoidHom, s.property⟩) g).trans (CrossedCocycle.ofSemidirectHom_apply _ _ g)

end Lift

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- A section over the identity. The second coordinate is part of the type. -/
abbrev ContinuousSection (μ : Γ →* MulAut H) := ContinuousLift μ (ContinuousMonoidHom.id Γ)

namespace ContinuousSection

variable {μ : Γ →* MulAut H}

/-- Continuous sections of the absolute L-group, expressed as crossed cocycles. -/
def equiv (μ : Γ →* MulAut H) :
    {c : CrossedCocycle μ // Continuous c} ≃ ContinuousSection μ :=
  ContinuousLift.equiv μ (ContinuousMonoidHom.id Γ)

@[simp] theorem equiv_apply_left (c : {c : CrossedCocycle μ // Continuous c}) (g : Γ) :
    ((equiv μ c).val g).left = c.val g :=
  ContinuousLift.equiv_apply_left (β := μ) (η := ContinuousMonoidHom.id Γ) c g

/-- The cocycle of a section, retaining the action in its type. -/
def cocycle (s : ContinuousSection μ) : CrossedCocycle μ := ((equiv μ).symm s).val

@[simp] theorem equiv_symm_val (s : ContinuousSection μ) :
    ((equiv μ).symm s).val = cocycle s :=
  (rfl)

@[simp] theorem cocycle_apply (s : ContinuousSection μ) (g : Γ) :
    cocycle s g = (s.val g).left :=
  ContinuousLift.equiv_symm_apply (β := μ) (η := ContinuousMonoidHom.id Γ) s g

@[simp] theorem cocycle_equiv (c : {c : CrossedCocycle μ // Continuous c}) :
    cocycle (equiv μ c) = c.val :=
  congrArg Subtype.val ((equiv μ).symm_apply_apply c)

theorem continuous_cocycle (s : ContinuousSection μ) : Continuous (cocycle s) :=
  ((equiv μ).symm s).property

@[ext] theorem ext {s t : ContinuousSection μ} (h : ∀ g, (s.val g).left = (t.val g).left) :
    s = t := by
  apply (equiv μ).symm.injective
  exact Subtype.ext (CrossedCocycle.ext fun g ↦
    (cocycle_apply s g).trans ((h g).trans (cocycle_apply t g).symm))

section Split

/-- A section of a split L-group is an ordinary continuous representation.
No commutativity assumption on H is necessary. -/
def split : (Γ →ₜ* H) ≃ ContinuousSection (1 : Γ →* MulAut H) :=
  Equiv.trans
    { toFun := fun r ↦ ⟨CrossedCocycle.equivMonoidHom.symm r.toMonoidHom,
          r.continuous.congr fun g ↦ (CrossedCocycle.equivMonoidHom_symm_apply _ g).symm⟩
      invFun := fun c ↦ ⟨CrossedCocycle.equivMonoidHom c.val,
          c.property.congr fun g ↦ (CrossedCocycle.equivMonoidHom_apply _ g).symm⟩
      left_inv := fun r ↦ ContinuousMonoidHom.ext fun g ↦
        DFunLike.congr_fun (CrossedCocycle.equivMonoidHom.apply_symm_apply r.toMonoidHom) g
      right_inv := fun _ ↦ Subtype.ext (CrossedCocycle.ext fun _ ↦ by simp) }
    (equiv 1)

@[simp] theorem split_left (r : Γ →ₜ* H) (g : Γ) : ((split r).val g).left = r g :=
  (equiv_apply_left (μ := 1) _ g).trans (CrossedCocycle.equivMonoidHom_symm_apply _ g)

@[simp] theorem split_symm_apply (s : ContinuousSection (1 : Γ →* MulAut H)) (g : Γ) :
    split.symm s g = (s.val g).left :=
  (CrossedCocycle.equivMonoidHom_apply (cocycle s) g).trans (cocycle_apply s g)

end Split

end ContinuousSection

end SemidirectProduct
