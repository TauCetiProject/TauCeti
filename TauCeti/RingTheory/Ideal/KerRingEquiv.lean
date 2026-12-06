/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Principal kernels along ring isomorphisms

Precomposing a ring homomorphism `g` with a ring isomorphism `e` transports generators of its
kernel: `x` generates the kernel of `g ∘ e` exactly when `e x` generates the kernel of `g`
(`RingHom.ker_comp_ringEquiv_eq_span_singleton_iff`). This moves a principal-kernel statement
proved for `g` to any reparametrisation of its source.
-/

public section

/-- Precomposing with a ring isomorphism `e` transports principal kernels: `x` generates the
kernel of `g ∘ e` exactly when `e x` generates the kernel of `g`. -/
theorem RingHom.ker_comp_ringEquiv_eq_span_singleton_iff {R S T : Type*} [Semiring R]
    [Semiring S] [Semiring T] (g : S →+* T) (e : R ≃+* S) (x : R) :
    RingHom.ker (g.comp (e : R →+* S)) = Ideal.span {x} ↔ RingHom.ker g = Ideal.span {e x} := by
  rw [← RingHom.comap_ker, Ideal.comap_coe, ← Set.image_singleton, ← Ideal.map_span e]
  exact ⟨fun h ↦ by rw [← h, Ideal.map_comap_of_surjective _ e.surjective],
    fun h ↦ by rw [h, Ideal.comap_map_of_bijective _ e.bijective]⟩
