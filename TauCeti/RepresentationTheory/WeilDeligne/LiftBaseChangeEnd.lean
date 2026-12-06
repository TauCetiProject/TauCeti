/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

/-!
# Determination of Weil–Deligne parameters by nonpositive-degree elements

Let `W` be a group with an arithmetic degree homomorphism `deg : W →* Multiplicative ℤ`. Because
every `w : W` satisfies either `(deg w).toAdd ≤ 0` or `(deg w⁻¹).toAdd ≤ 0`, two group
homomorphisms `W →* M` that agree on all elements of nonpositive degree are equal on all of `W`
(`MonoidHom.eq_of_eq_on_nonpos_deg`).

Combining this with the injectivity of `Submodule.liftBaseChangeEnd` shows that for a spanning
`E`-submodule `D ⊆ M` with bijective `D.subtype.liftBaseChange B`, the `B`-linear extensions over
all Weil pairs `(s, m)` with `(deg s).toAdd = -(m : ℤ)` uniquely determine a representation
`r : Representation E W D` on all of `W`, and hence uniquely determine a
`TauCeti.WeilDeligneParameter` on `D` with zero monodromy (`N = 0`).

## Main results

* `MonoidHom.eq_of_eq_on_nonpos_deg`: two monoid homomorphisms out of a group `W` that agree on
  all elements of nonpositive degree are equal.
* `Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`: two `E`-linear representations of `W`
  on `D` whose `B`-linear extensions on `M` agree on every Weil pair `(s, m)` with
  `(deg s).toAdd = -(m : ℤ)` are equal.
* `TauCeti.WeilDeligneParameter.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg`: two
  `TauCeti.WeilDeligneParameter`s on `D` with `N = 0` whose `B`-linear extensions on `M` agree on
  every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)` are equal.
-/

public section

open Module

/-- If two monoid homomorphisms from a group `W` agree on every element of nonpositive degree with
respect to `deg : W →* Multiplicative ℤ`, then they are equal on all of `W`. -/
theorem MonoidHom.eq_of_eq_on_nonpos_deg {W M : Type*} [Group W] [Monoid M]
    (deg : W →* Multiplicative ℤ) (f g : W →* M)
    (hnonpos : ∀ s : W, (deg s).toAdd ≤ 0 → f s = g s) :
    f = g := by
  ext w
  by_cases hw : (deg w).toAdd ≤ 0
  · exact hnonpos w hw
  · simpa using eq_on_inv f g (hnonpos w⁻¹ (by simp; omega))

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

/-- Two `TauCeti.WeilDeligneParameter`s on `D` with zero monodromy (`N = 0`) are equal if their
`B`-linear extensions on `M` agree on every Weil pair `(s, m)` with `(deg s).toAdd = -(m : ℤ)`. -/
theorem eq_of_liftBaseChangeEnd_eq_on_nonpos_deg {E B M W : Type*} [Field E] [CommSemiring B]
    [Algebra E B] [AddCommGroup M] [Module E M] [Module B M] [IsScalarTower E B M] [Group W]
    [TopologicalSpace W] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) (deg : W →* Multiplicative ℤ)
    (q : ℕ) (P₁ P₂ : TauCeti.WeilDeligneParameter E W D deg q) (hN₁ : P₁.N = 0) (hN₂ : P₂.N = 0)
    (hweil : ∀ (s : W) (m : ℕ), (deg s).toAdd = -(m : ℤ) →
      D.liftBaseChangeEnd B hbij (P₁.r s) = D.liftBaseChangeEnd B hbij (P₂.r s)) :
    P₁ = P₂ := by
  have hr : P₁.r = P₂.r :=
    Representation.eq_of_liftBaseChangeEnd_eq_on_nonpos_deg D hbij deg P₁.r P₂.r hweil
  cases P₁
  cases P₂
  simp only at hr hN₁ hN₂
  subst hr
  simp [hN₁, hN₂]

end TauCeti.WeilDeligneParameter
