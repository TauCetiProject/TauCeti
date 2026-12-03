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
* `Representation.ofLinearAut`: the representation induced by an action by linear automorphisms.
* `Representation.ofLinearAutConj`: the equivalence induced by conjugating such an action.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W]

/-- The **transport** of a representation `ρ` on `V` along a linear equivalence `e : V ≃ₗ[A] W`:
the representation of `G` on `W` in which `g` acts by `e ∘ ρ g ∘ e⁻¹`. -/
def transport (ρ : Representation A G V) (e : V ≃ₗ[A] W) : Representation A G W :=
  (e.conjAlgEquiv A).toMonoidHom.comp ρ

@[simp]
theorem transport_apply (ρ : Representation A G V) (e : V ≃ₗ[A] W) (g : G) (w : W) :
    ρ.transport e g w = e (ρ g (e.symm w)) := by
  simp [transport, LinearEquiv.conjAlgEquiv_apply]

/-- A linear equivalence `e` is an equivalence of representations from `ρ` to its transport
`ρ.transport e`. -/
def transportEquiv (ρ : Representation A G V) (e : V ≃ₗ[A] W) : ρ.Equiv (ρ.transport e) :=
  .mk e fun g ↦ by ext; simp

@[simp]
theorem toLinearEquiv_transportEquiv (ρ : Representation A G V) (e : V ≃ₗ[A] W) :
    (ρ.transportEquiv e).toLinearEquiv = e :=
  (rfl)

@[simp]
theorem transportEquiv_apply (ρ : Representation A G V) (e : V ≃ₗ[A] W) (v : V) :
    ρ.transportEquiv e v = e v :=
  (rfl)

/-- A monoid action by `A`-linear automorphisms gives a linear representation. -/
def ofLinearAut (ρ : G →* (V ≃ₗ[A] V)) : Representation A G V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

/-- The representation induced by `ρ` acts at `g` by evaluating the linear automorphism `ρ g`. -/
@[simp] theorem ofLinearAut_apply (ρ : G →* (V ≃ₗ[A] V)) (g : G) (v : V) :
    ofLinearAut ρ g v = ρ g v := by
  rw [ofLinearAut]
  simp only [MonoidHom.comp_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap]

/-- A linear automorphism `a` intertwines the representation induced by `ρ` with that
induced by the pointwise conjugate of `ρ` by `a`. -/
def ofLinearAutConj (ρ : G →* (V ≃ₗ[A] V)) (a : V ≃ₗ[A] V) :
    (ofLinearAut ρ).Equiv (ofLinearAut ((↑(MulAut.conj a) : (V ≃ₗ[A] V) →* (V ≃ₗ[A] V)).comp ρ)) :=
  Equiv.mk a fun g ↦ by
    ext v
    simp [MulAut.conj_apply, mul_apply_eq_comp]

/-- The underlying linear equivalence of `ofLinearAutConj ρ a` is `a`. -/
@[simp] theorem toLinearEquiv_ofLinearAutConj (ρ : G →* (V ≃ₗ[A] V)) (a : V ≃ₗ[A] V) :
    (ofLinearAutConj ρ a).toLinearEquiv = a := by
  rw [ofLinearAutConj, Equiv.toLinearEquiv_mk']

/-- The intertwining equivalence `ofLinearAutConj ρ a` acts by `a` on vectors. -/
@[simp] theorem ofLinearAutConj_apply (ρ : G →* (V ≃ₗ[A] V)) (a : V ≃ₗ[A] V) (v : V) :
    ofLinearAutConj ρ a v = a v := by
  rw [ofLinearAutConj, Equiv.mk_apply]

/-- The inverse of `ofLinearAutConj ρ a` acts by the inverse of `a`. -/
@[simp] theorem ofLinearAutConj_symm_apply (ρ : G →* (V ≃ₗ[A] V)) (a : V ≃ₗ[A] V) (v : V) :
    (ofLinearAutConj ρ a).symm v = a.symm v := by
  rw [← Equiv.coe_symm, toLinearEquiv_ofLinearAutConj]

end Representation
