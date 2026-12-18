/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CoreTransport

/-!
# Transporting invariant inner-product cores

An invariant positive-definite Hermitian form remains invariant when transported along a linear
equivalence that intertwines the two endomorphisms. The equivalence need not be unitary.
-/

public section

namespace InnerProductSpace.Core

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- If `P` intertwines `A` with `B` and `H` is invariant under `A`, then the inner-product core
transported along `P` is invariant under `B`. The equivalence `P` need not be unitary. -/
theorem transport_invariant (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W)
    (A : V →ₗ[𝕜] V) (B : W →ₗ[𝕜] W) (hP : Function.Semiconj P A B)
    (hH : ∀ v₁ v₂, H.inner (A v₁) (A v₂) = H.inner v₁ v₂) (w₁ w₂ : W) :
    (H.transport P).inner (B w₁) (B w₂) = (H.transport P).inner w₁ w₂ := by
  rw [transport_inner, transport_inner,
    hP.inverse_left P.symm_apply_apply P.apply_symm_apply w₁,
    hP.inverse_left P.symm_apply_apply P.apply_symm_apply w₂]
  exact hH (P.symm w₁) (P.symm w₂)

end InnerProductSpace.Core
