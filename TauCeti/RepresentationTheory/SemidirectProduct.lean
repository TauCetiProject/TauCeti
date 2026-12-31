/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic

/-!
# Representations of a semidirect product from covariant pairs

Let `φ : G →* MulAut N` define the semidirect product `N ⋊[φ] G`, with
`(n, g) * (n', g') = (n * φ g n', g * g')`. A representation `ρ` of `N` and a representation `σ`
of `G` on the same module form a *covariant pair* when `σ g ∘ ρ n = ρ (φ g n) ∘ σ g` for all `g`
and `n`. Such a pair defines the representation `(n, g) ↦ ρ n ∘ σ g` of `N ⋊[φ] G`
(`Representation.semidirectProductLift`), which restricts to `ρ` along `SemidirectProduct.inl` and
to `σ` along `SemidirectProduct.inr`. This is the representation-theoretic counterpart of
Mathlib's `SemidirectProduct.lift`, whose target is required to be a group; here the target is
the monoid of linear endomorphisms. A Weil representation `W` of a symplectic group together with
the Schrödinger representation `π` of a Heisenberg group is such a pair, by Egorov covariance,
and the resulting representation `(h, g) ↦ π(h) W(g)` is the Weil–Heisenberg representation.
-/

public section

namespace Representation

open SemidirectProduct

variable {k N G V : Type*} [CommSemiring k] [Group N] [Group G] [AddCommMonoid V] [Module k V]
  {φ : G →* MulAut N}

/-- **The representation of a semidirect product defined by a covariant pair.** If `ρ` and `σ`
are representations of `N` and `G` on the same module with `σ g * ρ n = ρ (φ g n) * σ g`, then
`(n, g) ↦ ρ n * σ g` is a representation of `N ⋊[φ] G`. -/
def semidirectProductLift (ρ : Representation k N V) (σ : Representation k G V)
    (h : ∀ g n, σ g * ρ n = ρ (φ g n) * σ g) : Representation k (N ⋊[φ] G) V where
  toFun x := ρ x.left * σ x.right
  map_one' := by simp
  map_mul' x y := by
    rw [mul_left, mul_right, map_mul, map_mul, mul_assoc, ← mul_assoc (ρ _) (σ x.right), ← h,
      mul_assoc, mul_assoc]

variable (ρ : Representation k N V) (σ : Representation k G V)
  (h : ∀ g n, σ g * ρ n = ρ (φ g n) * σ g)

/-- The element `(n, g)` acts by `ρ n * σ g`. -/
theorem semidirectProductLift_apply (x : N ⋊[φ] G) :
    ρ.semidirectProductLift σ h x = ρ x.left * σ x.right :=
  (rfl)

/-- The restriction to `N` along `SemidirectProduct.inl` is `ρ`. -/
@[simp]
theorem semidirectProductLift_inl (n : N) : ρ.semidirectProductLift σ h (inl n) = ρ n := by
  simp [semidirectProductLift_apply]

/-- The restriction to `G` along `SemidirectProduct.inr` is `σ`. -/
@[simp]
theorem semidirectProductLift_inr (g : G) : ρ.semidirectProductLift σ h (inr g) = σ g := by
  simp [semidirectProductLift_apply]

/-- The pullback along `SemidirectProduct.inl` is `ρ`. -/
@[simp]
theorem semidirectProductLift_comp_inl : (ρ.semidirectProductLift σ h).comp inl = ρ :=
  MonoidHom.ext (semidirectProductLift_inl ρ σ h)

/-- The pullback along `SemidirectProduct.inr` is `σ`. -/
@[simp]
theorem semidirectProductLift_comp_inr : (ρ.semidirectProductLift σ h).comp inr = σ :=
  MonoidHom.ext (semidirectProductLift_inr ρ σ h)

/-- **Uniqueness of the lift.** Every representation `τ` of `N ⋊[φ] G` is the lift of its
restrictions to `N` and to `G`, which form a covariant pair. -/
theorem eq_semidirectProductLift (τ : Representation k (N ⋊[φ] G) V) :
    τ = semidirectProductLift (τ.comp inl) (τ.comp inr) (fun g n ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul,
        inl_aut, mul_assoc _ (inr g⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]) :=
  MonoidHom.ext fun x ↦ by
    rw [semidirectProductLift_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul,
      inl_left_mul_inr_right]

end Representation
