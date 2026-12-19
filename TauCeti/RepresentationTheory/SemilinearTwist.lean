/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.End

/-!
# Scalar twists of semilinear actions

A unit-valued cocycle for an action on a commutative semiring twists an additive action
that is semilinear over that scalar action.

## Main definitions

* `TauCeti.scalarTwist`: the twisted family of additive maps.

## Main results

* `TauCeti.scalarTwist_apply`: evaluation of the twisted map.
* `TauCeti.scalarTwist_isAction`: the twisted family is a semilinear action.
* `TauCeti.scalarTwist_equivariant_iff`: common twists preserve and reflect equivariance.
* `TauCeti.scalarTwist_inv`: inverse twists cancel.
* `TauCeti.character_isCocycle`: a character with fixed values satisfies the cocycle law.

## References

* Deligne (1990), §1.13(a)–(b) and §1.10 (torsors of fiber functors).
-/

@[expose] public section

namespace TauCeti

variable {G R V W : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Scale each additive map by the corresponding unit. -/
def scalarTwist (c : G → Rˣ) (ρ : G → V →+ V) (g : G) : V →+ V where
  toFun x := (c g : R) • ρ g x
  map_zero' := by simp
  map_add' x y := by simp [smul_add]

/-- Evaluate a scalar twist on a vector. -/
@[simp] theorem scalarTwist_apply (c : G → Rˣ) (ρ : G → V →+ V) (g : G) (x : V) :
    scalarTwist c ρ g x = (c g : R) • ρ g x := (rfl)

variable [Monoid G] in
/-- A normalized scalar cocycle twists a semilinear monoid action into a semilinear action.
The scalar automorphisms may be any family over which the original action is semilinear. -/
theorem scalarTwist_isAction (σ : G → (R ≃+* R)) (ρ : G →* AddMonoid.End V)
    (hρ : ∀ g r x, ρ g (r • x) = σ g r • ρ g x)
    (c : G → Rˣ) (h1 : c 1 = 1)
    (hc : ∀ g h, (c (g * h) : R) = (c g : R) * σ g (c h : R)) :
    (∀ x, scalarTwist c ρ 1 x = x) ∧
    (∀ g h x, scalarTwist c ρ (g * h) x = scalarTwist c ρ g (scalarTwist c ρ h x)) ∧
    (∀ g r x, scalarTwist c ρ g (r • x) = σ g r • scalarTwist c ρ g x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    -- Expose the additive maps underlying `AddMonoid.End` before rewriting.
    change (c 1 : R) • ρ 1 x = x
    rw [h1, map_one]
    exact one_smul R x
  · intro g h x
    change (c (g * h) : R) • ρ (g * h) x = (c g : R) • ρ g ((c h : R) • ρ h x)
    have hm : ρ (g * h) x = ρ g (ρ h x) :=
      congrArg (fun f : AddMonoid.End V => f x) (map_mul ρ g h)
    rw [hc, hm, hρ, smul_smul]
  · intro g r x
    change (c g : R) • ρ g (r • x) = σ g r • ((c g : R) • ρ g x)
    rw [hρ, smul_smul, smul_smul, mul_comm (c g : R)]

/-- Equivariance of a linear map is preserved and reflected by a common unit-valued twist. -/
theorem scalarTwist_equivariant_iff (c : G → Rˣ) (ρ : G → V →+ V) (τ : G → W →+ W)
    (f : V →ₗ[R] W) :
    (∀ g x, f (scalarTwist c ρ g x) = scalarTwist c τ g (f x)) ↔
      ∀ g x, f (ρ g x) = τ g (f x) := by
  simp only [scalarTwist_apply, map_smul]
  constructor
  · intro h g x
    have e := congrArg (fun y : W => ((c g)⁻¹ : Rˣ) • y) (h g x)
    -- The action of units is the action of their underlying scalars.
    change ((c g)⁻¹ : Rˣ) • ((c g) • f (ρ g x)) =
      ((c g)⁻¹ : Rˣ) • ((c g) • τ g (f x)) at e
    simpa [smul_smul] using e
  · intro h g x
    rw [h g x]

-- The left-hand side is simplified by `scalarTwist_apply`.
/-- Twisting by the pointwise inverse units cancels the original twist. -/
theorem scalarTwist_inv (c : G → Rˣ) (ρ : G → V →+ V) (g : G) (x : V) :
    scalarTwist (fun g => (c g)⁻¹) (scalarTwist c ρ) g x = ρ g x := by
  simp only [scalarTwist_apply]
  change (c g)⁻¹ • (c g • ρ g x) = ρ g x
  simp [smul_smul]

variable [Monoid G] in
/-- A character whose values are fixed by all scalar automorphisms satisfies the cocycle law. -/
theorem character_isCocycle (σ : G → (R ≃+* R)) (χ : G →* Rˣ)
    (hχ : ∀ g h, σ g (χ h : R) = (χ h : R)) :
    (χ 1 = 1) ∧ ∀ g h, (χ (g * h) : R) = (χ g : R) * σ g (χ h : R) := by
  refine ⟨map_one χ, fun g h => ?_⟩
  simp only [hχ g h, map_mul, Units.val_mul]

end TauCeti