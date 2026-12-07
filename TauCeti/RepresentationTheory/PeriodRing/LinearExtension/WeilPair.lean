/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Determination of Weil-group representations from linear extensions on Weil pairs

Let `W` be a group equipped with an arithmetic degree homomorphism `deg : W →* Multiplicative ℤ`
(modeling the Weil group `W_K` with the exponent of arithmetic Frobenius). A *Weil pair* is a
pair `(s, m)` with `s : W`, `m : ℕ`, and `Multiplicative.toAdd (deg s) = -(m : ℤ)`, which is
equivalent to `Multiplicative.toAdd (deg s) ≤ 0`. Since `deg` is a group homomorphism, every
`w : W` satisfies either `Multiplicative.toAdd (deg w) ≤ 0` or
`Multiplicative.toAdd (deg w⁻¹) ≤ 0`, so two monoid homomorphisms out of `W` that agree on all
elements of nonpositive degree agree on all of `W`.

Consequently, for any `E`-submodule `D : Submodule E (B ⊗[F] V)` (such as `D_pst(V) = D_pcris(V)`
or `D_B(V)`), a representation `r : Representation E W D` is uniquely determined on all of `W` by
any family of `B`-linear extensions `β s : Module.End B (B ⊗[F] V)` agreeing with `r s` on `D`
over all elements `s : W` with `Multiplicative.toAdd (deg s) ≤ 0`. In particular, when Fontaine's
comparison map `ρ.periodComparison B E` is bijective, `r` is uniquely determined by the family
`ρ.periodLinearExt B E hbij (r s)` over all `s : W` with `Multiplicative.toAdd (deg s) ≤ 0`.

## Main results

* `MonoidHom.eq_of_eqOn_of_forall_mem_or_inv_mem`: two monoid homomorphisms from a group `W` that
  agree on a subset `S ⊆ W` containing `w` or `w⁻¹` for every `w : W` are equal.
* `MonoidHom.eq_of_eqOn_toAdd_nonpos`: two monoid homomorphisms from a group `W` with degree
  `deg : W →* Multiplicative ℤ` that agree whenever `Multiplicative.toAdd (deg s) ≤ 0` are equal.
* `Representation.eq_of_linearExt_eq_on_weilPairs`: two representations `r₁, r₂` of `W` on
  `D : Submodule E (B ⊗[F] V)` whose `B`-linear extensions agree on all elements of nonpositive
  degree are equal on all of `W`.
* `Representation.eq_of_periodLinearExt_eq_on_weilPairs`: specialization to
  `Representation.periodLinearExt` when `ρ.periodComparison B E` is bijective.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace MonoidHom

/-- Two monoid homomorphisms from a group `W` that agree on a subset `S ⊆ W` containing `w` or
`w⁻¹` for every `w : W` are equal. -/
@[to_additive /-- Two additive monoid homomorphisms from an additive group `W` that agree on a
subset `S ⊆ W` containing `w` or `-w` for every `w : W` are equal. -/]
theorem eq_of_eqOn_of_forall_mem_or_inv_mem {W M : Type*} [Group W] [Monoid M]
    {S : Set W} (hS : ∀ w : W, w ∈ S ∨ w⁻¹ ∈ S) {f g : W →* M}
    (h : ∀ s ∈ S, f s = g s) : f = g := by
  ext w
  rcases hS w with hw | hw
  · exact h w hw
  · simpa using eq_on_inv f g (h w⁻¹ hw)

/-- Two monoid homomorphisms from a group `W` equipped with `deg : W →* Multiplicative ℤ` that
agree on all `s : W` with `Multiplicative.toAdd (deg s) ≤ 0` are equal on all of `W`. -/
theorem eq_of_eqOn_toAdd_nonpos {W M : Type*} [Group W] [Monoid M]
    (deg : W →* Multiplicative ℤ) {f g : W →* M}
    (h : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → f s = g s) : f = g :=
  eq_of_eqOn_of_forall_mem_or_inv_mem (S := {s | Multiplicative.toAdd (deg s) ≤ 0}) (fun w ↦ by
    simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv, Left.neg_nonpos_iff]
    exact le_total _ 0) h

end MonoidHom

namespace Representation

section Submodule

variable {F B E V W : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V] [Module F V] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
  [Group W]

/-- **Determination of a Weil-group representation from `B`-linear extensions on Weil pairs.**
If `deg : W →* Multiplicative ℤ`, and two representations `r₁, r₂ : Representation E W D`
on an `E`-submodule `D ≤ B ⊗[F] V` admit `B`-linear extensions `β₁, β₂` over all elements
`s : W` with `Multiplicative.toAdd (deg s) ≤ 0` that coincide on every such `s`, then `r₁ = r₂`
on all of `W`. -/
theorem eq_of_linearExt_eq_on_weilPairs (deg : W →* Multiplicative ℤ)
    {D : Submodule E (B ⊗[F] V)} {r₁ r₂ : Representation E W D}
    (β₁ β₂ : W → Module.End B (B ⊗[F] V))
    (hβ₁ : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → ∀ x : D, β₁ s x = r₁ s x)
    (hβ₂ : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → ∀ x : D, β₂ s x = r₂ s x)
    (heq : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 → β₁ s = β₂ s) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eqOn_toAdd_nonpos deg fun s hs ↦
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
theorem eq_of_periodLinearExt_eq_on_weilPairs (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) (deg : W →* Multiplicative ℤ)
    {r₁ r₂ : Representation E W (ρ.periodInvariants B E)}
    (heq : ∀ s : W, Multiplicative.toAdd (deg s) ≤ 0 →
      ρ.periodLinearExt B E hbij (r₁ s) = ρ.periodLinearExt B E hbij (r₂ s)) :
    r₁ = r₂ :=
  MonoidHom.eq_of_eqOn_toAdd_nonpos deg fun s hs ↦
    ρ.periodLinearExt_injective hbij (heq s hs)

end PeriodLinearExt

end Representation
