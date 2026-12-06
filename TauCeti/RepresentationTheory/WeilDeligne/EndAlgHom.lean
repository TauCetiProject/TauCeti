/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

import TauCeti.RepresentationTheory.EndAlgHom

/-!
# Determination of Weil–Deligne parameters by nonpositive-degree elements

Applying `Representation.eq_of_endAlgHom_eq_on_nonpos_deg` to the underlying representation of a
`TauCeti.WeilDeligneParameter` shows that for any injective `E`-linear base-change map
`α : N →ₗ[E] M` (`IsBaseChange B α`), the `B`-linear extensions `h.endAlgHom` over all Weil pairs
`(s, m)` with `(deg s).toAdd = -(m : ℤ)` uniquely determine a `TauCeti.WeilDeligneParameter` on
`N` once its monodromy `P.N` is fixed (for example `P.N = 0` in the potentially crystalline case).

## Main results

* `TauCeti.WeilDeligneParameter.eq_of_endAlgHom_eq_on_nonpos_deg`: two
  `TauCeti.WeilDeligneParameter`s on `N` with equal monodromy (`P₁.N = P₂.N`) whose `B`-linear
  extensions along an injective base change `α : N →ₗ[E] M` agree on every Weil pair `(s, m)` with
  `(deg s).toAdd = -(m : ℤ)` are equal.
-/

public section

open Module

namespace TauCeti.WeilDeligneParameter

/-- Two `TauCeti.WeilDeligneParameter`s on `N` with equal monodromy (`P₁.N = P₂.N`) are equal if
their `B`-linear extensions along an injective base change `h : IsBaseChange B α` agree on every
Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`. -/
theorem eq_of_endAlgHom_eq_on_nonpos_deg {E B N M W : Type*} [Field E] [CommSemiring B]
    [Algebra E B] [AddCommGroup N] [Module E N] [AddCommMonoid M] [Module E M] [Module B M]
    [IsScalarTower E B M] [Group W] [TopologicalSpace W] {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (hα : Function.Injective α) (deg : W →* Multiplicative ℤ) (q : ℕ)
    (P₁ P₂ : TauCeti.WeilDeligneParameter E W N deg q) (hN : P₁.N = P₂.N)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      h.endAlgHom (P₁.r s) = h.endAlgHom (P₂.r s)) :
    P₁ = P₂ :=
  WeilDeligneParameter.ext
    (Representation.eq_of_endAlgHom_eq_on_nonpos_deg h hα deg P₁.r P₂.r hweil) hN

end TauCeti.WeilDeligneParameter
