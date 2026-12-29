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

open SemidirectProduct

namespace TauCeti.SemidirectProduct

variable {H : Type*} [Group H] [TopologicalSpace H]

section Lift

variable {Γ Q : Type*} [Monoid Γ] [Group Q] [TopologicalSpace Γ] [TopologicalSpace Q]

/-- A continuous homomorphism whose composite with the projection equals `η`. -/
abbrev ContinuousLift (β : Q →* MulAut H) (η : Γ →ₜ* Q) :=
  {s : Γ →ₜ* (H ⋊[β] Q) // rightHom.comp s.toMonoidHom = η.toMonoidHom}

/-- Continuous crossed cocycles for the pullback action `β ∘ η` correspond to
continuous lifts of `η`. The lift of `c` sends `g` to `(c g, η g)`, and the inverse
takes the first coordinate. -/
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

theorem ContinuousLift.equiv_symm_apply (s : ContinuousLift β η) (g : Γ) :
    ((ContinuousLift.equiv β η).symm s).val g = (s.val g).left :=
  (DFunLike.congr_fun (CrossedCocycle.semidirectHomEquiv_symm_apply
    ⟨s.val.toMonoidHom, s.property⟩) g).trans (CrossedCocycle.ofSemidirectHom_apply _ _ g)

namespace ContinuousLift

/-- The lift with trivial first coordinate. -/
def canonical (β : Q →* MulAut H) (η : Γ →ₜ* Q) : ContinuousLift β η :=
  ⟨⟨inr.comp η.toMonoidHom, continuous_inr.comp η.continuous⟩, by
    ext g
    exact rightHom_inr (φ := β) (η g)⟩

@[simp] theorem canonical_apply (β : Q →* MulAut H) (η : Γ →ₜ* Q) (g : Γ) :
    (canonical β η).val g = inr (η g) :=
  MonoidHom.comp_apply inr η.toMonoidHom g

/-- The crossed cocycle of a lift for the pullback action. -/
def cocycle (s : ContinuousLift β η) : CrossedCocycle (β.comp (η : Γ →* Q)) :=
  ((equiv β η).symm s).val

@[simp] theorem equiv_symm_val (s : ContinuousLift β η) :
    ((equiv β η).symm s).val = cocycle s :=
  (rfl)

@[simp] theorem cocycle_apply (s : ContinuousLift β η) (g : Γ) :
    cocycle s g = (s.val g).left :=
  equiv_symm_apply s g

@[simp] theorem cocycle_equiv
    (c : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c}) :
    cocycle (equiv β η c) = c.val :=
  congrArg Subtype.val ((equiv β η).symm_apply_apply c)

/-- The homomorphism built from the first coordinate of a lift is the lift itself. -/
@[simp] theorem toSemidirectHom_cocycle (s : ContinuousLift β η) :
    (cocycle s).toSemidirectHom = s.val.toMonoidHom := by
  ext g
  · exact (CrossedCocycle.left_toSemidirectHom _ g).trans (cocycle_apply s g)
  · exact (CrossedCocycle.right_toSemidirectHom _ g).trans (s.right_apply g).symm

theorem continuous_cocycle (s : ContinuousLift β η) : Continuous (cocycle s) :=
  ((equiv β η).symm s).property

@[ext] theorem ext {s t : ContinuousLift β η} (h : ∀ g, (s.val g).left = (t.val g).left) :
    s = t :=
  Subtype.ext (ContinuousMonoidHom.ext fun g ↦ SemidirectProduct.ext (h g)
    ((s.right_apply g).trans (t.right_apply g).symm))

/-- If every `η g` acts trivially on the kernel, the first coordinate identifies lifts of
`η` with continuous homomorphisms into the kernel, even for a monoid source. -/
def continuousMonoidHomEquiv (h : ∀ g x, β (η g) x = x) :
    (Γ →ₜ* H) ≃ ContinuousLift β η := by
  refine Equiv.trans
    { toFun := fun r ↦
        ⟨CrossedCocycle.ofMonoidHom r.toMonoidHom (fun g d ↦ h g (r d)), by
          rw [funext (CrossedCocycle.ofMonoidHom_apply _ _)]
          exact r.continuous⟩
      invFun := fun c ↦
        { toFun := c.val
          map_one' := c.val.apply_one
          map_mul' := fun g d ↦ by
            rw [c.val.apply_mul, MonoidHom.comp_apply]
            exact congrArg (c.val g * ·) (h g (c.val d))
          continuous_toFun := c.property }
      left_inv := ?_
      right_inv := ?_ }
    (equiv β η)
  · intro r
    apply ContinuousMonoidHom.ext
    intro g
    exact CrossedCocycle.ofMonoidHom_apply (α := β.comp (η : Γ →* Q))
      r.toMonoidHom (fun a b ↦ h a (r b)) g
  · intro c
    apply Subtype.ext
    apply CrossedCocycle.ext
    intro g
    rw [CrossedCocycle.ofMonoidHom_apply]
    -- The inverse homomorphism has the underlying function of the cocycle as its toFun.
    rfl

@[simp] theorem continuousMonoidHomEquiv_apply_left (h : ∀ g x, β (η g) x = x)
    (r : Γ →ₜ* H) (g : Γ) :
    ((continuousMonoidHomEquiv h r).val g).left = r g :=
  (equiv_apply_left (β := β) (η := η) _ g).trans
    (CrossedCocycle.ofMonoidHom_apply r.toMonoidHom (fun a b ↦ h a (r b)) g)

@[simp] theorem continuousMonoidHomEquiv_symm_apply (h : ∀ g x, β (η g) x = x)
    (s : ContinuousLift β η) (g : Γ) :
    (continuousMonoidHomEquiv h).symm s g = (s.val g).left :=
  equiv_symm_apply s g

end ContinuousLift

end Lift

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- A continuous section of the projection to the second factor. -/
abbrev ContinuousSection (μ : Γ →* MulAut H) := ContinuousLift μ (ContinuousMonoidHom.id Γ)

namespace ContinuousSection

variable {μ : Γ →* MulAut H}

/-- Continuous sections of a semidirect product correspond to continuous crossed cocycles. -/
def equiv (μ : Γ →* MulAut H) :
    {c : CrossedCocycle μ // Continuous c} ≃ ContinuousSection μ :=
  -- The action μ.comp (MonoidHom.id Γ) reduces to μ. All section formulas use
  -- this identification of the cocycles for the two actions.
  ContinuousLift.equiv μ (ContinuousMonoidHom.id Γ)

@[simp] theorem equiv_apply_left (c : {c : CrossedCocycle μ // Continuous c}) (g : Γ) :
    ((equiv μ c).val g).left = c.val g :=
  ContinuousLift.equiv_apply_left (β := μ) (η := ContinuousMonoidHom.id Γ) c g

@[simp] theorem equiv_symm_val (s : ContinuousSection μ) :
    ((equiv μ).symm s).val = ContinuousLift.cocycle s :=
  (rfl)

/-- Continuous sections are the continuous splittings of the semidirect product extension. -/
def splittingEquiv (μ : Γ →* MulAut H) :
    ContinuousSection μ ≃ {t : (toGroupExtension μ).Splitting // Continuous t} :=
  (equiv μ).symm.trans <| CrossedCocycle.splittingEquiv.subtypeEquiv fun c ↦ by
    rw [CrossedCocycle.splittingEquiv_apply, SemidirectProduct.continuous_iff]
    simp only [CrossedCocycle.left_toSplitting, right_splitting, iff_self_and]
    exact fun _ ↦ continuous_id

@[simp] theorem splittingEquiv_apply (s : ContinuousSection μ) :
    (splittingEquiv μ s).val = (ContinuousLift.cocycle s).toSplitting :=
  CrossedCocycle.splittingEquiv_apply (ContinuousLift.cocycle s)

-- Evaluate before simplifying the splitting itself to a cocycle.
@[simp↓] theorem splittingEquiv_apply_apply (s : ContinuousSection μ) (g : Γ) :
    (splittingEquiv μ s).val g = s.val g := by
  rw [splittingEquiv_apply]
  exact SemidirectProduct.ext ((CrossedCocycle.left_toSplitting _ g).trans
    (ContinuousLift.cocycle_apply s g)) ((right_splitting _ g).trans (s.right_apply g).symm)

@[simp] theorem splittingEquiv_symm_apply
    (t : {t : (toGroupExtension μ).Splitting // Continuous t}) (g : Γ) :
    ((splittingEquiv μ).symm t).val g = t.val g := by
  rw [← splittingEquiv_apply_apply, Equiv.apply_symm_apply]

@[simp] theorem cocycle_splittingEquiv_symm
    (t : {t : (toGroupExtension μ).Splitting // Continuous t}) :
    ContinuousLift.cocycle ((splittingEquiv μ).symm t) = t.val.toCrossedCocycle := by
  exact CrossedCocycle.toSplitting_injective (α := μ) <|
    (splittingEquiv_apply ((splittingEquiv μ).symm t)).symm.trans
      ((congrArg Subtype.val ((splittingEquiv μ).apply_symm_apply t)).trans
        (CrossedCocycle.toSplitting_toCrossedCocycle t.val).symm)

end ContinuousSection

end TauCeti.SemidirectProduct
