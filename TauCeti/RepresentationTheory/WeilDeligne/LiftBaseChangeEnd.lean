/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

import TauCeti.Algebra.Group.Equiv.TypeTags

/-!
# Determination of Weil–Deligne parameters by nonpositive-degree elements

Combining `MonoidHom.eq_of_eq_on_nonpos_deg` with the injectivity of `Submodule.liftBaseChangeEnd`
shows that for a spanning `E`-submodule `D ⊆ M` with bijective `D.subtype.liftBaseChange B`, the
`B`-linear extensions over all Weil pairs `(s, m)` with `(deg s).toAdd = -(m : ℤ)` uniquely
determine a representation `r : Representation E W D` on all of `W`, and hence uniquely determine a
`TauCeti.WeilDeligneParameter` on `D` once its monodromy `N` is fixed (for example `N = 0` in the
potentially crystalline case).

## Main results

* `Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`: two `E`-linear representations of `W`
  on `D` whose `B`-linear extensions on `M` agree on every Weil pair `(s, m)` with
  `(deg s).toAdd = -(m : ℤ)` are equal.
* `TauCeti.WeilDeligneParameter.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`: two
  `TauCeti.WeilDeligneParameter`s on `D` with equal monodromy (`P₁.N = P₂.N`) whose `B`-linear
  extensions on `M` agree on every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)` are equal.
-/

public section

open Module

namespace Representation

/-- If two `E`-linear representations of a group `W` on `D` have the same `B`-linear extensions on
`M` at every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`, then they are equal on all of
`W`. -/
theorem eq_of_liftBaseChangeEnd_eq_on_nonpos_deg {E B M W : Type*} [CommSemiring E]
    [CommSemiring B] [Algebra E B] [AddCommMonoid M] [Module E M] [Module B M]
    [IsScalarTower E B M] [Group W] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (deg : W →* Multiplicative ℤ) (r₁ r₂ : Representation E W D)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      D.liftBaseChangeEnd B hbij (r₁ s) = D.liftBaseChangeEnd B hbij (r₂ s)) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eq_on_nonpos_deg deg r₁ r₂ fun s hs ↦
    D.liftBaseChangeEnd_injective hbij <| hweil s (-(deg s).toAdd).toNat (by omega)

end Representation

namespace TauCeti.WeilDeligneParameter

/-- Two `TauCeti.WeilDeligneParameter`s on `D` with equal monodromy (`P₁.N = P₂.N`) are equal if
their `B`-linear extensions on `M` agree on every Weil pair `(s, m)` with
`(deg s).toAdd = -(m : ℤ)`. -/
theorem eq_of_liftBaseChangeEnd_eq_on_nonpos_deg {E B M W : Type*} [Field E] [CommSemiring B]
    [Algebra E B] [AddCommGroup M] [Module E M] [Module B M] [IsScalarTower E B M] [Group W]
    [TopologicalSpace W] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) (deg : W →* Multiplicative ℤ)
    (q : ℕ) (P₁ P₂ : TauCeti.WeilDeligneParameter E W D deg q) (hN : P₁.N = P₂.N)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      D.liftBaseChangeEnd B hbij (P₁.r s) = D.liftBaseChangeEnd B hbij (P₂.r s)) :
    P₁ = P₂ := by
  have hr : P₁.r = P₂.r :=
    Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg D hbij deg P₁.r P₂.r hweil
  cases P₁
  cases P₂
  simp only at hr hN
  subst hr hN
  rfl

end TauCeti.WeilDeligneParameter
