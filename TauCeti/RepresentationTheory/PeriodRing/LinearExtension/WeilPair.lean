/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
import TauCeti.Algebra.Group.Hom.EqOn

/-!
# Determination of Weil-group representations from linear extensions on Weil pairs

Let `W` be a group equipped with an arithmetic degree homomorphism `deg : W →* Multiplicative ℤ`
(modeling the Weil group `W_K` with the exponent of arithmetic Frobenius). A *Weil pair* is a
pair `(s, m)` with `s : W`, `m : ℕ`, and `Multiplicative.toAdd (deg s) = -(m : ℤ)`, which is
equivalent to `Multiplicative.toAdd (deg s) ≤ 0` (i.e., `deg s ≤ 1`). By
`MonoidHom.eq_of_eqOn_le_one`, two monoid homomorphisms out of `W` that agree on all elements of
nonpositive degree are equal on all of `W`.

Consequently, for any `E`-submodule `D : Submodule E M` (such as `D_pst(V) = D_pcris(V)` for
potentially crystalline `V`, or `D_B(V)` inside `M = B ⊗[F] V`), a representation
`r : Representation E W D` is uniquely determined on all of `W` by any family of extensions
`β s : M → M` agreeing with `r s` on `D` over all elements `s : W` with
`Multiplicative.toAdd (deg s) ≤ 0`. In particular, when Fontaine's comparison map
`ρ.periodComparison B E` is bijective, `r` is uniquely determined by the family
`ρ.periodLinearExt B E hbij (r s)` over all `s : W` with `Multiplicative.toAdd (deg s) ≤ 0`.

## Main results

* `Representation.eq_of_extension_eqOn_deg_nonpos`: two representations `r₁, r₂` of `W` on an
  `E`-submodule `D : Submodule E M` whose extensions to `M` agree on all elements of nonpositive
  degree are equal on all of `W`.
* `Representation.eq_of_periodLinearExt_eqOn_deg_nonpos`: specialization to
  `Representation.periodLinearExt` when `ρ.periodComparison B E` is bijective.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

namespace Representation

section Submodule

variable {E M W : Type*} [CommSemiring E] [AddCommMonoid M] [Module E M] [Group W]

/-- **Determination of a Weil-group representation from extensions on Weil pairs.**
If `deg : W →* Multiplicative ℤ`, and two representations `r₁, r₂ : Representation E W D`
on an `E`-submodule `D ≤ M` admit extensions `β₁, β₂ : W → M → M` over all elements
`s : W` with `Multiplicative.toAdd (deg s) ≤ 0` that coincide on every such `s`, then `r₁ = r₂`
on all of `W`. -/
theorem eq_of_extension_eqOn_deg_nonpos (deg : W →* Multiplicative ℤ)
    {D : Submodule E M} {r₁ r₂ : Representation E W D}
    (β₁ β₂ : W → M → M)
    (hβ₁ : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → ∀ x : D, β₁ s x = r₁ s x)
    (hβ₂ : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → ∀ x : D, β₂ s x = r₂ s x)
    (heq : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → β₁ s = β₂ s) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eqOn_le_one deg fun s hs ↦
    LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [← hβ₁ s hs x, ← hβ₂ s hs x, heq s hs]

end Submodule

section PeriodLinearExt

variable {F G B E V W : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [Group W]

/-- When Fontaine's comparison map `ρ.periodComparison B E` is bijective, two representations
`r₁, r₂ : Representation E W (ρ.periodInvariants B E)` whose `B`-linear extensions
`ρ.periodLinearExt B E hbij (rᵢ s)` agree on all `s : W` with
`Multiplicative.toAdd (deg s) ≤ 0` are equal on all of `W`. -/
theorem eq_of_periodLinearExt_eqOn_deg_nonpos (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) (deg : W →* Multiplicative ℤ)
    {r₁ r₂ : Representation E W (ρ.periodInvariants B E)}
    (heq : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 →
      ρ.periodLinearExt B E hbij (r₁ s) = ρ.periodLinearExt B E hbij (r₂ s)) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eqOn_le_one deg fun s hs ↦
    ρ.periodLinearExt_injective hbij (heq s hs)

end PeriodLinearExt

end Representation
