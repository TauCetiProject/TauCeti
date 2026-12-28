/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.MulOpposite

/-!
# The automorphism of a continuous involutive anti-automorphism

Let `σ` be a continuous map of a group `G` with continuous inversion that reverses products,
`σ (x * y) = σ y * σ x`, and is an involution, `σ (σ x) = x`. Then `z ↦ σ z⁻¹` is a continuous
automorphism of `G` which is its own inverse
(`TauCeti.ContinuousMulEquiv.ofAntiInvolution`). Changes of variables through it turn the
anti-automorphism `σ` into an automorphism with square the identity, as in the proof of Gel'fand's
criterion.
-/

public section

namespace TauCeti

namespace ContinuousMulEquiv

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] {σ : G → G}

/-- The continuous automorphism `z ↦ σ z⁻¹` of a continuous map `σ` with `σ (x * y) = σ y * σ x`
and `σ (σ x) = x`. It is its own inverse (`TauCeti.ContinuousMulEquiv.ofAntiInvolution_symm`). -/
def ofAntiInvolution (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) : G ≃ₜ* G where
  toFun z := σ z⁻¹
  invFun z := σ z⁻¹
  left_inv z := by simp [map_inv_of_map_mul_rev hσmul, hσσ]
  right_inv z := by simp [map_inv_of_map_mul_rev hσmul, hσσ]
  map_mul' x y := by simp [hσmul]
  continuous_toFun := hσc.comp continuous_inv
  continuous_invFun := hσc.comp continuous_inv

@[simp]
theorem ofAntiInvolution_apply (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) (z : G) : ofAntiInvolution hσc hσmul hσσ z = σ z⁻¹ :=
  (rfl)

/-- The automorphism `z ↦ σ z⁻¹` is its own inverse. -/
@[simp]
theorem ofAntiInvolution_symm (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x) :
    (ofAntiInvolution hσc hσmul hσσ).symm = ofAntiInvolution hσc hσmul hσσ :=
  (rfl)

end ContinuousMulEquiv

end TauCeti
