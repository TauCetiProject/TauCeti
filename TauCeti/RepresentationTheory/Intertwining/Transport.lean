/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Transport of a representation along a linear equivalence

A representation `ρ` of `G` on `V` and a linear equivalence `e : V ≃ₗ[A] W` give a representation
of `G` on `W`, acting by `e ∘ ρ g ∘ e⁻¹`, for which `e` is an equivalence of representations. This
moves a representation to another model of its space, which may live in another universe: for
instance onto the image of an injective linear map, through `LinearEquiv.ofInjective`.

## Main definitions

* `Representation.transport`: the representation `g ↦ e ∘ ρ g ∘ e⁻¹` on `W`.
* `Representation.transportEquiv`: `e` as an equivalence from `ρ` to `ρ.transport e`.
-/

public section

namespace Representation

variable {A G V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W]

/-- The **transport** of a representation `ρ` on `V` along a linear equivalence `e : V ≃ₗ[A] W`:
the representation of `G` on `W` in which `g` acts by `e ∘ ρ g ∘ e⁻¹`. -/
def transport (ρ : Representation A G V) (e : V ≃ₗ[A] W) : Representation A G W :=
  e.conjRingEquiv.toMonoidHom.comp ρ

/-- The transported action evaluates by applying the inverse equivalence, the action, then the
forward equivalence. -/
@[simp]
theorem transport_apply (ρ : Representation A G V) (e : V ≃ₗ[A] W) (g : G) (w : W) :
    ρ.transport e g w = e (ρ g (e.symm w)) :=
  (rfl)

/-- A linear equivalence `e` is an equivalence of representations from `ρ` to its transport
`ρ.transport e`. -/
def transportEquiv (ρ : Representation A G V) (e : V ≃ₗ[A] W) : ρ.Equiv (ρ.transport e) :=
  .mk e fun g ↦ by ext; simp

/-- The underlying linear equivalence of `transportEquiv` is the transporting equivalence. -/
@[simp]
theorem toLinearEquiv_transportEquiv (ρ : Representation A G V) (e : V ≃ₗ[A] W) :
    (ρ.transportEquiv e).toLinearEquiv = e :=
  (rfl)

/-- The forward map of `transportEquiv` acts by the transporting equivalence. -/
@[simp]
theorem transportEquiv_apply (ρ : Representation A G V) (e : V ≃ₗ[A] W) (v : V) :
    ρ.transportEquiv e v = e v :=
  (rfl)

/-- The inverse of `transportEquiv` acts by the inverse of the transporting linear equivalence. -/
@[simp] theorem transportEquiv_symm_apply (ρ : Representation A G V) (e : V ≃ₗ[A] W) (w : W) :
    (ρ.transportEquiv e).symm w = e.symm w := by
  rw [← Equiv.coe_symm, toLinearEquiv_transportEquiv]

/-- A constant linear equivalence preserves equivariance for the transported representation. -/
theorem transport_apply_equivariant {X : Type*} [MulAction G X] (ρ : Representation A G V)
    (e : V ≃ₗ[A] W) (F : X → V) (hF : ∀ g x, F (g • x) = ρ g (F x))
    (g : G) (x : X) :
    e (F (g • x)) = ρ.transport e g (e (F x)) := by
  rw [hF, transport_apply, e.symm_apply_apply]

/-- Transporting the representation induced by a linear automorphism-valued parameter is the
same as conjugating that parameter. -/
theorem transport_toLinearMapMonoidHom_comp (σ : G →* (V ≃ₗ[A] V)) (e : V ≃ₗ[A] V) :
    transport (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp σ) e =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        ((MulAut.conj e).toMonoidHom.comp σ) := by
  ext g v
  simp only [transport_apply, MonoidHom.comp_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_apply_eq_comp, LinearEquiv.coe_inv]
end Representation
