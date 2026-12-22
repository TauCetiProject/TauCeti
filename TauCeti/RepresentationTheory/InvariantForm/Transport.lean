/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CoreTransport

/-!
# Pulling back and transporting invariant inner-product cores

An invariant positive-definite Hermitian form stays invariant when pulled back along an injective
linear map that intertwines the two endomorphisms; for instance, restriction to a stable subspace.
In particular it stays invariant when transported along an intertwining linear equivalence, which
need not be unitary.
-/

public section

namespace InnerProductSpace.Core

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- If an injective linear map `f` intertwines `B` with `A` and `H` is invariant under `A`, then
the pullback of `H` along `f` is invariant under `B`. -/
theorem comap_invariant (H : InnerProductSpace.Core 𝕜 V) (f : W →ₗ[𝕜] V)
    (hf : Function.Injective f) (A : V →ₗ[𝕜] V) (B : W →ₗ[𝕜] W)
    (hf' : Function.Semiconj f B A) (hH : ∀ v₁ v₂, H.inner (A v₁) (A v₂) = H.inner v₁ v₂)
    (w₁ w₂ : W) :
    (H.comap f hf).inner (B w₁) (B w₂) = (H.comap f hf).inner w₁ w₂ := by
  rw [comap_inner, comap_inner, hf' w₁, hf' w₂]
  exact hH (f w₁) (f w₂)

/-- If `P` intertwines `A` with `B` and `H` is invariant under `A`, then the inner-product core
transported along `P` is invariant under `B`. The equivalence `P` need not be unitary. -/
theorem transport_invariant (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W)
    (A : V →ₗ[𝕜] V) (B : W →ₗ[𝕜] W) (hP : Function.Semiconj P A B)
    (hH : ∀ v₁ v₂, H.inner (A v₁) (A v₂) = H.inner v₁ v₂) (w₁ w₂ : W) :
    (H.transport P).inner (B w₁) (B w₂) = (H.transport P).inner w₁ w₂ := by
  simpa only [comap_inner, transport_inner, LinearEquiv.coe_toLinearMap] using
    H.comap_invariant P.symm.toLinearMap P.symm.injective A B
      (hP.inverse_left P.symm_apply_apply P.apply_symm_apply) hH w₁ w₂

end InnerProductSpace.Core
