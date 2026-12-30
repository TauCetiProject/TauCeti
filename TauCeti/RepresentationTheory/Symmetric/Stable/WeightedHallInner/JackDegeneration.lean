/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.PowerSeries.OneSubPow

/-!
# Macdonald's `(q, t)`-scalar product degenerates to the `α`-scalar product

Let `R` be a commutative `ℚ`-algebra, and let `q` and `t` be power series over `R` in a variable `h`
with `q = 1 + α b h + O(h²)` and `t = 1 + b h + O(h²)` for a unit `b` of `R`. The main case is
`q = exp (α h)`, `t = exp h`. The weights of Macdonald's scalar product
`⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ) / (1 - t^λᵢ)`
(`TauCeti.SymmetricFunction.macdonaldHallInner`) are then power series in `h`, and
`(1 - qʳ) / (1 - tʳ)` has the constant term `α` for every `r ≥ 1`. So on symmetric functions with
coefficients in `R⟦h⟧` the `(q, t)`-scalar product has values in `R⟦h⟧`, and its constant term in
`h` is the scalar product `⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)` of the Jack functions
(`TauCeti.SymmetricFunction.jackHallInner`) at the constant terms of the two arguments.

The `(q, t)`-scalar product is defined over a field, so the coefficients are mapped to a field `F`
by a ring homomorphism `ι : R⟦h⟧ →+* F` with `ι h ≠ 0`. If `R` is a field, `ι` can be the inclusion
of `R⟦h⟧` in the field `R⸨h⸩` of Laurent series. When `ι` is injective, orthogonality for the
`(q, t)`-scalar product passes to the limit `h → 0`.

This is the comparison of the scalar products in obtaining the Jack functions as limits of the
Macdonald functions `P_λ(q, t)`. The comparison of the operators is in
`TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.JackDegeneration`.

## Main results

* `TauCeti.SymmetricFunction.exists_map_eq_macdonaldHallInner_and_constantCoeff_eq`: the
  `(q, t)`-scalar product of symmetric functions over `R⟦h⟧` is a power series in `h` whose constant
  term is the `α`-scalar product of their constant terms.
* `TauCeti.SymmetricFunction.exists_map_eq_macdonaldHallInner_exp_and_constantCoeff_eq`: the case
  `q = exp (α h)`, `t = exp h`.
* `TauCeti.SymmetricFunction.jackHallInner_map_constantCoeff_eq_zero`: the constant terms in `h` of
  symmetric functions that are orthogonal for the `(q, t)`-scalar product, for an injective `ι`, are
  orthogonal for the `α`-scalar product.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 10: the scalar product `⟨p_λ, p_μ⟩_α` as the limit of `⟨p_λ, p_μ⟩_(q,t)` for `q = t^α`,
  `t → 1`.
-/

public section

open PowerSeries

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F : Type*} [Field F] [CharZero F]

/-- **The `(q, t)`-scalar product degenerates to the `α`-scalar product**: let `q` and `t` be power
series over a `ℚ`-algebra `R` with constant term `1`, such that the linear coefficient of `t` is a
unit and that of `q` is `α` times it. Let `ι : R⟦X⟧ →+* F` be a homomorphism to a field with
`ι X ≠ 0`, for instance the inclusion of `R⟦X⟧` in the Laurent series if `R` is a field. Then the
`(q, t)`-scalar product of symmetric functions `x` and `y` with coefficients in `R⟦X⟧` is the image
of a power series, whose constant term is the `α`-scalar product of the constant terms of `x` and
`y`. -/
theorem exists_map_eq_macdonaldHallInner_and_constantCoeff_eq (ι : R⟦X⟧ →+* F) (hι : ι X ≠ 0)
    {q t : R⟦X⟧} {α : R} (hq₀ : constantCoeff q = 1) (ht₀ : constantCoeff t = 1)
    (hq₁ : coeff 1 q = α * coeff 1 t) (ht₁ : IsUnit (coeff 1 t)) (x y : SymmetricFunction R⟦X⟧) :
    ∃ c : R⟦X⟧, ι c = macdonaldHallInner F (ι q) (ι t) (map ι x) (map ι y) ∧
      constantCoeff c = jackHallInner R α (map constantCoeff x) (map constantCoeff y) := by
  have hunit (r : ℕ) (hr : 0 < r) : IsUnit (r * coeff 1 t) :=
    (isUnit_natCast_of_ne_zero ℚ hr.ne').mul ht₁
  -- The weights `(1 - qʳ) / (1 - tʳ)` are power series with the constant term `α`.
  choose! w hw hwα using fun r h ↦
    exists_one_sub_pow_mul_eq_and_constantCoeff_eq hq₀ ht₀ hq₁ (hunit r h)
  refine ⟨weightedHallInner R⟦X⟧ w x y,
    (macdonaldHallInner_map_eq_weightedHallInner ι hw (fun r h h' ↦ ?_) x y).symm, ?_⟩
  · obtain ⟨u, hu⟩ := (associated_X_one_sub_pow_iff ht₀).2 (hunit r h)
    refine mul_ne_zero hι (u.isUnit.map ι).ne_zero ?_
    rw [← map_mul, hu, map_sub, map_one, map_pow, h', sub_self]
  · rw [← weightedHallInner_map, weightedHallInner_congr hwα, jackHallInner_def]

/-- **The degeneration at `q = exp (α h)`, `t = exp h`**: for symmetric functions `x` and `y` with
coefficients in `R⟦h⟧`, the `(q, t)`-scalar product is a power series in `h`, and its constant term
is the `α`-scalar product of the constant terms of `x` and `y`. The values are compared in a field
`F` by a homomorphism `ι : R⟦h⟧ →+* F` with `ι h ≠ 0`. -/
theorem exists_map_eq_macdonaldHallInner_exp_and_constantCoeff_eq (ι : R⟦X⟧ →+* F) (hι : ι X ≠ 0)
    (α : R) (x y : SymmetricFunction R⟦X⟧) :
    ∃ c : R⟦X⟧,
      ι c = macdonaldHallInner F (ι (rescale α (exp R))) (ι (exp R)) (map ι x) (map ι y) ∧
      constantCoeff c = jackHallInner R α (map constantCoeff x) (map constantCoeff y) :=
  exists_map_eq_macdonaldHallInner_and_constantCoeff_eq ι hι
    (by simp) (by simp) (by simp [coeff_exp]) (by simp [coeff_exp]) x y

/-- **Orthogonality passes to the limit**: let `q`, `t` and `α` be as in
`TauCeti.SymmetricFunction.exists_map_eq_macdonaldHallInner_and_constantCoeff_eq`, and let `ι` be an
injective homomorphism from `R⟦X⟧` to a field. If symmetric functions `x` and `y` with coefficients
in `R⟦X⟧` are orthogonal for the `(q, t)`-scalar product, then their constant terms are orthogonal
for the `α`-scalar product. -/
theorem jackHallInner_map_constantCoeff_eq_zero {ι : R⟦X⟧ →+* F} (hι : Function.Injective ι)
    {q t : R⟦X⟧} {α : R} (hq₀ : constantCoeff q = 1) (ht₀ : constantCoeff t = 1)
    (hq₁ : coeff 1 q = α * coeff 1 t) (ht₁ : IsUnit (coeff 1 t)) {x y : SymmetricFunction R⟦X⟧}
    (h : macdonaldHallInner F (ι q) (ι t) (map ι x) (map ι y) = 0) :
    jackHallInner R α (map constantCoeff x) (map constantCoeff y) = 0 := by
  have : Nontrivial R := (ι.comp C).domain_nontrivial
  obtain ⟨c, hc, hc'⟩ := exists_map_eq_macdonaldHallInner_and_constantCoeff_eq ι
    ((map_ne_zero_iff ι hι).2 X_ne_zero) hq₀ ht₀ hq₁ ht₁ x y
  rw [← hc', (map_eq_zero_iff ι hι).1 (hc.trans h), map_zero]

end TauCeti.SymmetricFunction
