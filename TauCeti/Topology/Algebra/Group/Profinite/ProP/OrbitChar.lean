/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import Mathlib.Topology.Algebra.Monoid.AddChar

/-!
# Orbit characters of a pro-`p` group

Let `A` be a pro-`p` group and `χ : A →* M` a homomorphism to a monoid. Every `a ∈ A` has
`p`-adic powers `a ^ z`, `z ∈ ℤ_p`, forming the continuous homomorphism
`TauCeti.IsProP.padicPowHom a : Multiplicative ℤ_[p] →ₜ* A`. Composing it with `χ` gives the
**orbit character** of `χ` at `a`, the additive character

```text
z ↦ χ(a ^ z),   ℤ_p → M
```

(`TauCeti.IsProP.orbitChar`). It is the restriction of `χ` to the one-parameter subgroup through
`a`; it is continuous when `χ` is, and is then determined by its value `χ(a)` at `z = 1`.

When `χ` is a continuous character with values in a complete ultrametric normed ring `R` over
`ℤ_p`, the orbit character is the Mahler series `z ↦ ∑ₙ (z choose n) tⁿ = (1 + t) ^ z` with
`t = χ(a) - 1` (`TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`); in particular `t` is
topologically nilpotent (`TauCeti.IsProP.tendsto_apply_sub_one_pow`).

## Main definitions

* `TauCeti.IsProP.orbitChar`: the orbit character `z ↦ χ(a ^ z)`.

## Main results

* `TauCeti.IsProP.orbitChar_natCast`, `TauCeti.IsProP.orbitChar_intCast`: on integers the orbit
  character is `χ(a ^ k)`, the sequence of powers of `χ(a)` on natural numbers.
* `TauCeti.IsProP.orbitChar_one`, `TauCeti.IsProP.orbitChar_mul_apply`: the orbit character is
  trivial at `a = 1` and multiplicative in commuting elements.
* `TauCeti.IsProP.continuous_orbitChar`: the orbit character of a continuous `χ` is continuous.
* `TauCeti.IsProP.eq_orbitChar`: a continuous additive character of `ℤ_p` with value `χ(a)` at
  `1` is the orbit character.
* `TauCeti.IsProP.tendsto_apply_sub_one_pow`: `(χ(a) - 1) ^ n → 0`.
* `TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`: the orbit character is the Mahler series
  `(1 + (χ(a) - 1)) ^ z`.

## References

* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

open Filter Topology

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]

section Monoid

variable {M : Type*} [Monoid M]

/-- **The orbit character** of a homomorphism `χ : A →* M` from a pro-`p` group at `a ∈ A`: the
additive character `z ↦ χ(a ^ z)` of `ℤ_p`, the composite of `χ` with the `p`-adic power map
`TauCeti.IsProP.padicPowHom a`. -/
noncomputable def orbitChar (hA : IsProP p A) (χ : A →* M) (a : A) : AddChar ℤ_[p] M :=
  AddChar.toMonoidHomEquiv.symm (χ.comp (hA.padicPowHom a))

/-- The defining formula of the orbit character. -/
theorem orbitChar_apply (hA : IsProP p A) (χ : A →* M) (a : A) (z : ℤ_[p]) :
    hA.orbitChar χ a z = χ (hA.padicPow a z) := by
  simp [orbitChar]

/-- On natural numbers the orbit character is the sequence of powers `χ(a) ^ n`. -/
@[simp]
theorem orbitChar_natCast (hA : IsProP p A) (χ : A →* M) (a : A) (n : ℕ) :
    hA.orbitChar χ a n = χ a ^ n := by
  simp [orbitChar_apply]

/-- On numeric literals the orbit character is the corresponding power of `χ(a)`. -/
@[simp]
theorem orbitChar_ofNat (hA : IsProP p A) (χ : A →* M) (a : A) (n : ℕ) [n.AtLeastTwo] :
    hA.orbitChar χ a ofNat(n) = χ a ^ OfNat.ofNat n := by
  simpa using hA.orbitChar_natCast χ a (OfNat.ofNat n)

/-- The orbit character takes the value `χ(a)` at `1`. -/
@[simp]
theorem orbitChar_apply_one (hA : IsProP p A) (χ : A →* M) (a : A) :
    hA.orbitChar χ a 1 = χ a := by
  simpa using hA.orbitChar_natCast χ a 1

/-- On integers the orbit character is `χ(a ^ k)`. -/
@[simp]
theorem orbitChar_intCast (hA : IsProP p A) (χ : A →* M) (a : A) (k : ℤ) :
    hA.orbitChar χ a k = χ (a ^ k) := by
  simp [orbitChar_apply]

/-- The orbit character at the identity is the trivial character. -/
@[simp]
theorem orbitChar_one (hA : IsProP p A) (χ : A →* M) : hA.orbitChar χ 1 = 1 :=
  DFunLike.ext _ _ fun z ↦ by simp [orbitChar_apply]

/-- The orbit character is multiplicative in commuting elements: `χ((ab) ^ z) = χ(a ^ z) χ(b ^ z)`
when `a` and `b` commute. -/
@[simp]
theorem orbitChar_mul_apply (hA : IsProP p A) (χ : A →* M) {a b : A} (hab : Commute a b)
    (z : ℤ_[p]) : hA.orbitChar χ (a * b) z = hA.orbitChar χ a z * hA.orbitChar χ b z := by
  simp [orbitChar_apply, hA.mul_padicPow a b hab]

/-- The orbit character of a continuous homomorphism is continuous. -/
theorem continuous_orbitChar [TopologicalSpace M] (hA : IsProP p A) {χ : A →* M}
    (hχ : Continuous χ) (a : A) : Continuous (hA.orbitChar χ a) :=
  hχ.comp ((hA.padicPowHom a).continuous.comp continuous_ofAdd)

/-- **Uniqueness of the orbit character.** A continuous additive character `ψ` of `ℤ_p` with
values in a Hausdorff monoid is the orbit character of a continuous `χ` at `a` as soon as
`ψ(1) = χ(a)`. -/
theorem eq_orbitChar [TopologicalSpace M] [T2Space M] (hA : IsProP p A) {χ : A →* M}
    (hχ : Continuous χ) {a : A} {ψ : AddChar ℤ_[p] M} (hψ : Continuous ψ) (h1 : ψ 1 = χ a) :
    ψ = hA.orbitChar χ a :=
  DenseRange.addChar_eq_of_eval_one_eq PadicInt.denseRange_natCast hψ (hA.continuous_orbitChar hχ a)
    (by simpa using h1)

end Monoid

section Mahler

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R]

/-- For a continuous character `χ` of a pro-`p` group with values in an ultrametric normed ring
over `ℤ_p`, the element `χ(a) - 1` is topologically nilpotent. -/
theorem tendsto_apply_sub_one_pow (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ) (a : A) :
    Tendsto (fun n ↦ (χ a - 1) ^ n) atTop (𝓝 0) := by
  simpa using AddChar.tendsto_eval_one_sub_pow (hA.continuous_orbitChar hχ a)

/-- **The orbit character is a Mahler series.** For `R` complete, the orbit character of a
continuous `χ` at `a` is the character `z ↦ (1 + t) ^ z = ∑ₙ (z choose n) tⁿ` with
`t = χ(a) - 1`. -/
theorem orbitChar_eq_addChar_of_value_at_one [CompleteSpace R] (hA : IsProP p A) {χ : A →* R}
    (hχ : Continuous χ) (a : A) (hr : Tendsto (fun n ↦ (χ a - 1) ^ n) atTop (𝓝 0)) :
    hA.orbitChar χ a = PadicInt.addChar_of_value_at_one (χ a - 1) hr :=
  PadicInt.eq_addChar_of_value_at_one hr (hA.continuous_orbitChar hχ a) (by simp)

end Mahler

end TauCeti.IsProP
