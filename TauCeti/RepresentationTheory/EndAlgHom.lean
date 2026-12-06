/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.End.BaseChange

import TauCeti.Algebra.Group.Hom.Ext

/-!
# Determination of representations by nonpositive-degree base-change extensions

Combining `MonoidHom.eq_of_eq_on_nonpos_deg` with `IsBaseChange.endAlgHom_injective` shows that
for any injective `E`-linear base-change map `α : N →ₗ[E] M` (`IsBaseChange B α`), the `B`-linear
extensions `h.endAlgHom` over all pairs `(s, m)` with `(deg s).toAdd = -(m : ℤ)` uniquely
determine a representation `r : Representation E W N` on all of `W`.

## Main results

* `Representation.eq_of_endAlgHom_eq_on_nonpos_deg`: two `E`-linear representations of `W` on `N`
  whose `B`-linear extensions along an injective base change `α : N →ₗ[E] M` agree on every pair
  `(s, m)` with `(deg s).toAdd = -(m : ℤ)` are equal.
-/

public section

open Module

namespace Representation

/-- If two `E`-linear representations of a group `W` on `N` have the same `B`-linear extensions
along an injective base change `h : IsBaseChange B α` at every pair `(s, m)` with
`(deg s).toAdd = -(m : ℤ)`, then they are equal on all of `W`. -/
theorem eq_of_endAlgHom_eq_on_nonpos_deg {E B N M W : Type*} [CommSemiring E] [CommSemiring B]
    [Algebra E B] [AddCommMonoid N] [Module E N] [AddCommMonoid M] [Module E M] [Module B M]
    [IsScalarTower E B M] [Group W] {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (hα : Function.Injective α) (deg : W →* Multiplicative ℤ) (r₁ r₂ : Representation E W N)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      h.endAlgHom (r₁ s) = h.endAlgHom (r₂ s)) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eq_on_nonpos_deg deg r₁ r₂ fun s hs ↦
    h.endAlgHom_injective hα <| hweil s (-(deg s).toAdd).toNat (by omega)

end Representation
