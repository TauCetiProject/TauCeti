/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Precomposition with a representation

A representation `τ` of a monoid `G` on `M` acts from the right, by `u ↦ u ∘ τ g`, on every
submodule of `Hom(M, N)` which is stable under these compositions. This is a representation of the
opposite monoid.

## Main definitions

* `Representation.precomp`: the representation of `Gᵐᵒᵖ` by composition with `τ` on a stable
  submodule of `Hom(M, N)`.
-/

public section

namespace Representation

variable {R G M N : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- For a representation `τ` of `G` on `M` and a submodule `U` of `Hom(M, N)` stable under
composition with the operators `τ g`, the representation of the opposite monoid of `G` on `U` for
which `g` sends `u` to `u ∘ τ g`. -/
def precomp (τ : Representation R G M) (U : Submodule R (M →ₗ[R] N))
    (hU : ∀ g, ∀ u ∈ U, u ∘ₗ τ g ∈ U) : Representation R Gᵐᵒᵖ U where
  toFun g := (LinearMap.lcomp R N (τ g.unop)).restrict (p := U) (q := U) fun u hu ↦ by
    rw [LinearMap.lcomp_apply']
    exact hU _ u hu
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable {τ : Representation R G M} {U : Submodule R (M →ₗ[R] N)}
  (hU : ∀ g, ∀ u ∈ U, u ∘ₗ τ g ∈ U)

/-- The opposite of `g` acts on `u` by composition with `τ g`. -/
@[simp]
theorem coe_precomp_apply (g : Gᵐᵒᵖ) (u : U) :
    (τ.precomp U hU g u : M →ₗ[R] N) = u.val ∘ₗ τ g.unop := by
  ext
  simp [precomp]

end Representation
