/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.RingTheory.QCalculus.Plethystic.Admissible
public import TauCeti.RingTheory.QCalculus.Plethystic.PolylogSum
import Mathlib.Data.Finsupp.WellFounded
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.Data.PNat.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The potential, the discriminant and the root units of an admissible power series

Let `F(t, q)` be an admissible power series, with plethystic coefficients `L_n ∈ ℤ[q, q⁻¹]`. So

`log F = -∑ (n ≠ 0), ∑ (ℓ ≥ 1), L_n(q ^ ℓ) t ^ (ℓ n) / (ℓ (1 - q ^ ℓ))`.

This file defines the power series in `t` that describe `F` near the roots of unity. We collect the
`L_n` in one power series `L = ∑ L_n t ^ n` over `ℤ[T;T⁻¹]`. For a commutative `ℚ`-algebra `K` and a
unit `ζ` of `K`, the *potential* `V`, the *discriminant* `δ` and the *root unit* `U_m` are

* `V(t) = ∑ L_n(1) Li₂(t ^ n)`,
* `log δ(t) = ∑ (L_n(1) - 2 L_n'(1)) Li₁(t ^ n)`,
* `log U_m(t) = (m - 1) / (2 m) ∑ (L_n(1) - 2 L_n'(1)) Li₁(t ^ (m n))
    - ∑ (m ∤ ℓ), ∑ L_n(ζ ^ ℓ) t ^ (ℓ n) / (ℓ (1 - ζ ^ ℓ))`,

where `n` runs over the nonzero exponents and `Li_s(x) = ∑ (r ≥ 1), x ^ r / r ^ s`. If `ζ` is a
primitive `m`-th root of unity, then `V`, `δ` and `U_m` give the expansion of `F` at `q = ζ`, see
`TauCeti.RingTheory.QCalculus.Plethystic.RootExpansion`. The sum over the `ℓ` with `m ∤ ℓ` is the
sum over the residues `j = 1, …, m - 1` in the source, where the terms with `ℓ ≡ j` modulo `m` are
selected by an average over the `m`-th roots of unity.

The potential and the discriminant do not determine `L`. But the root units do, already for
infinitely many roots of unity.

## Main definitions

* `MvPowerSeries.plethysticPotential K L`: the potential `V`.
* `MvPowerSeries.plethysticDiscriminantExponent K L`, `MvPowerSeries.plethysticDiscriminant K L`:
  the series `∑ (L_n(1) - 2 L_n'(1)) t ^ n` and the discriminant `δ`.
* `MvPowerSeries.plethysticRootSum L m ζ`: the sum over the `ℓ` with `m ∤ ℓ` in `log U_m`.
* `MvPowerSeries.plethysticRootUnit L hm ζ`: the root unit `U_m`, for `hm : m ≠ 0`.

## Main results

* `MvPowerSeries.logOf_plethysticDiscriminant`, `MvPowerSeries.logOf_plethysticRootUnit`: the
  logarithms of the discriminant and of the root units.
* `MvPowerSeries.plethysticPotential_monomial`,
  `MvPowerSeries.plethysticDiscriminantExponent_monomial`: the potential and the exponents of the
  discriminant for a family with one member.
* `MvPowerSeries.plethysticPotential_add`, `MvPowerSeries.plethysticDiscriminant_add`,
  `MvPowerSeries.plethysticRootUnit_add`: the invariants of a product of two series, whose
  plethystic coefficients are the sums of those of the factors.
* `MvPowerSeries.plethysticPotential_eq_iff`, `MvPowerSeries.plethysticDiscriminant_eq_iff`: the
  potential is equivalent to the values `L_n(1)`, and the discriminant to `L_n(1) - 2 L_n'(1)`.
* `MvPowerSeries.coeff_eq_of_infinite_plethysticRootUnit_eq`,
  `MvPowerSeries.eq_of_infinite_plethysticRootUnit_eq`: the root units at infinitely many roots of
  unity determine `L` and `F`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §2.2, (65)–(67) and Corollary 2.4. In (67) the coefficient of
  `∑ L_n(1) Li₁(t ^ (m n))` has the opposite sign; the expansion at `q = ζ` needs
  `(m - 1) / (2 m)`.
-/

public section

open Finset LaurentPolynomial

namespace MvPowerSeries

variable {σ : Type*} (K : Type*) {K' : Type*} [CommRing K] [Algebra ℚ K] [CommRing K']
  [Algebra ℚ K']

/-! ### Families of integral Laurent polynomials -/

omit [Algebra ℚ K] [Algebra ℚ K'] in
/-- A ring homomorphism `φ` maps the values of integral Laurent polynomials at a unit `u` to their
values at `φ u`. -/
theorem map_map_laurentPolynomial_eval₂ (φ : K →+* K') (u : Kˣ) (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    map φ (map (LaurentPolynomial.eval₂ (Int.castRingHom K) u) L) =
      map (LaurentPolynomial.eval₂ (Int.castRingHom K') (Units.map (φ : K →* K') u)) L := by
  ext n
  rw [coeff_map, coeff_map, coeff_map, LaurentPolynomial.hom_eval₂,
    RingHom.ext_int (φ.comp (Int.castRingHom K)) (Int.castRingHom K')]

/-! ### The potential and the discriminant -/

/-- The *potential* `V(t) = ∑ (n ≠ 0), L_n(1) Li₂(t ^ n)` of a family `L` of integral Laurent
polynomials, as a power series over `K`. -/
noncomputable def plethysticPotential (L : MvPowerSeries σ ℤ[T;T⁻¹]) : MvPowerSeries σ K :=
  polylogSum 2 (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)

/-- The power series `∑ (L_n(1) - 2 L_n'(1)) t ^ n` of a family `L` of integral Laurent polynomials.
Its coefficients with `n ≠ 0` are the exponents in the discriminant, see
`plethysticDiscriminant`. -/
noncomputable def plethysticDiscriminantExponent :
    MvPowerSeries σ ℤ[T;T⁻¹] →+ MvPowerSeries σ K :=
  let e : ℤ[T;T⁻¹] →+ K := (LaurentPolynomial.eval₂ (Int.castRingHom K) 1).toAddMonoidHom
  AddMonoidHom.compLeft
    (e - (AddMonoidHom.mulLeft 2).comp (e.comp (derivative (R := ℤ)).toAddMonoidHom)) (σ →₀ ℕ)

/-- The *discriminant* `δ(t)` of a family `L` of integral Laurent polynomials: the power series over
`K` with constant coefficient `1` and `log δ = ∑ (n ≠ 0), (L_n(1) - 2 L_n'(1)) Li₁(t ^ n)`, see
`logOf_plethysticDiscriminant`. -/
noncomputable def plethysticDiscriminant (L : MvPowerSeries σ ℤ[T;T⁻¹]) : MvPowerSeries σ K :=
  (PowerSeries.exp K).subst (polylogSum 1 (plethysticDiscriminantExponent K L))

variable {K}

theorem plethysticPotential_def (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    plethysticPotential K L =
      polylogSum 2 (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L) :=
  (rfl)

omit [Algebra ℚ K] in
@[simp]
theorem coeff_plethysticDiscriminantExponent (L : MvPowerSeries σ ℤ[T;T⁻¹]) (n : σ →₀ ℕ) :
    coeff n (plethysticDiscriminantExponent K L) =
      LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (coeff n L) -
        2 * LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (derivative (coeff n L)) :=
  -- A power series is the function of its coefficients, and `compLeft` acts on the values.
  (rfl)

omit [Algebra ℚ K] in
/-- For a monomial `p t ^ k` the exponent series is the monomial `(p(1) - 2 p'(1)) t ^ k`. -/
@[simp]
theorem plethysticDiscriminantExponent_monomial (k : σ →₀ ℕ) (p : ℤ[T;T⁻¹]) :
    plethysticDiscriminantExponent K (monomial k p) =
      monomial k (LaurentPolynomial.eval₂ (Int.castRingHom K) 1 p -
        2 * LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (derivative p)) := by
  classical
  ext n
  rw [coeff_plethysticDiscriminantExponent, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

omit [Algebra ℚ K] [Algebra ℚ K'] in
/-- The exponents of the discriminant commute with homomorphisms of the coefficient ring. -/
theorem map_plethysticDiscriminantExponent (φ : K →+* K') (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    map φ (plethysticDiscriminantExponent K L) = plethysticDiscriminantExponent K' L := by
  ext n
  have hφ := RingHom.ext_int (φ.comp (Int.castRingHom K)) (Int.castRingHom K')
  simp [LaurentPolynomial.hom_eval₂, hφ, map_ofNat φ 2]

@[simp]
theorem constantCoeff_plethysticPotential (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    constantCoeff (plethysticPotential K L) = 0 :=
  constantCoeff_polylogSum _ _

@[simp]
theorem constantCoeff_plethysticDiscriminant (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    constantCoeff (plethysticDiscriminant K L) = 1 :=
  (PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_polylogSum _ _) _).trans
    (by simp)

/-- The logarithm of the discriminant is `∑ (n ≠ 0), (L_n(1) - 2 L_n'(1)) Li₁(t ^ n)`. -/
theorem logOf_plethysticDiscriminant (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    logOf (plethysticDiscriminant K L) = polylogSum 1 (plethysticDiscriminantExponent K L) :=
  logOf_subst_exp (constantCoeff_polylogSum _ _)

@[simp]
theorem plethysticPotential_zero : plethysticPotential K (0 : MvPowerSeries σ ℤ[T;T⁻¹]) = 0 := by
  rw [plethysticPotential, map_zero, map_zero]

/-- For a monomial `p t ^ k` with `k ≠ 0` the potential is `p(1) Li₂(t ^ k)`. -/
theorem plethysticPotential_monomial {k : σ →₀ ℕ} (hk : k ≠ 0) (p : ℤ[T;T⁻¹]) :
    plethysticPotential K (monomial k p) =
      C (LaurentPolynomial.eval₂ (Int.castRingHom K) 1 p) *
        (TauCeti.rationalPolylogSeries 2).subst (monomial k (1 : K)) := by
  rw [plethysticPotential_def, map_monomial, polylogSum_monomial 2 hk]

/-- The potential of a product of admissible series is the sum of the potentials. -/
theorem plethysticPotential_add (L L' : MvPowerSeries σ ℤ[T;T⁻¹]) :
    plethysticPotential K (L + L') = plethysticPotential K L + plethysticPotential K L' := by
  simp only [plethysticPotential, map_add]

/-- The discriminant of a product of admissible series is the product of the discriminants. -/
theorem plethysticDiscriminant_add (L L' : MvPowerSeries σ ℤ[T;T⁻¹]) :
    plethysticDiscriminant K (L + L') =
      plethysticDiscriminant K L * plethysticDiscriminant K L' := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [logOf_mul (by simp) (by simp)]
  simp only [logOf_plethysticDiscriminant, map_add]

@[simp]
theorem plethysticDiscriminant_zero :
    plethysticDiscriminant K (0 : MvPowerSeries σ ℤ[T;T⁻¹]) = 1 := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [logOf_plethysticDiscriminant, logOf_one, map_zero, map_zero]

/-- The potential commutes with homomorphisms of the coefficient ring. -/
theorem map_plethysticPotential (φ : K →+* K') (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    map φ (plethysticPotential K L) = plethysticPotential K' L := by
  rw [plethysticPotential, map_polylogSum, map_map_laurentPolynomial_eval₂, map_one,
    plethysticPotential]

/-- The discriminant commutes with homomorphisms of the coefficient ring. -/
theorem map_plethysticDiscriminant (φ : K →+* K') (L : MvPowerSeries σ ℤ[T;T⁻¹]) :
    map φ (plethysticDiscriminant K L) = plethysticDiscriminant K' L := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [← map_logOf φ (by simp), logOf_plethysticDiscriminant, map_polylogSum,
    map_plethysticDiscriminantExponent, logOf_plethysticDiscriminant]

/-- **The potential is equivalent to the values `L_n(1)`** for `n ≠ 0`. -/
theorem plethysticPotential_eq_iff {L L' : MvPowerSeries σ ℤ[T;T⁻¹]} :
    plethysticPotential K L = plethysticPotential K L' ↔ ∀ n ≠ 0,
      LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (coeff n L) =
        LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (coeff n L') := by
  simp only [plethysticPotential, polylogSum_eq_polylogSum_iff, coeff_map]

/-- **The discriminant is equivalent to the values `L_n(1) - 2 L_n'(1)`** for `n ≠ 0`. -/
theorem plethysticDiscriminant_eq_iff {L L' : MvPowerSeries σ ℤ[T;T⁻¹]} :
    plethysticDiscriminant K L = plethysticDiscriminant K L' ↔ ∀ n ≠ 0,
      coeff n (plethysticDiscriminantExponent K L) =
        coeff n (plethysticDiscriminantExponent K L') := by
  rw [← logOf_inj (by simp) (by simp), logOf_plethysticDiscriminant, logOf_plethysticDiscriminant,
    polylogSum_eq_polylogSum_iff]

/-! ### The root units -/

/-- The power series `∑ (m ∤ ℓ), ∑ (n ≠ 0), L_n(ζ ^ ℓ) t ^ (ℓ n) / (ℓ (1 - ζ ^ ℓ))` over the `ℓ ≥ 1`
that `m` does not divide. It is meant for a unit `ζ` such that these `1 - ζ ^ ℓ` are units, for
instance a root of the cyclotomic polynomial `Φ_m`. -/
noncomputable def plethysticRootSum (L : MvPowerSeries σ ℤ[T;T⁻¹]) (m : ℕ) (ζ : Kˣ) :
    MvPowerSeries σ K :=
  fun n ↦ ∑ r ∈ n.degree.divisors with ¬ m ∣ r, (r : ℚ)⁻¹ • (Ring.inverse (1 - (ζ : K) ^ r) *
    coeff n (adamsExpand 1 r.toPNat'
      (map (LaurentPolynomial.eval₂ (Int.castRingHom K) (ζ ^ r)) L)))

theorem coeff_plethysticRootSum (L : MvPowerSeries σ ℤ[T;T⁻¹]) (m : ℕ) (ζ : Kˣ) (n : σ →₀ ℕ) :
    coeff n (plethysticRootSum L m ζ) =
      ∑ r ∈ n.degree.divisors with ¬ m ∣ r, (r : ℚ)⁻¹ • (Ring.inverse (1 - (ζ : K) ^ r) *
        coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) (ζ ^ r)) L))) := by
  rw [coeff_apply, plethysticRootSum]

@[simp]
theorem constantCoeff_plethysticRootSum (L : MvPowerSeries σ ℤ[T;T⁻¹]) (m : ℕ) (ζ : Kˣ) :
    constantCoeff (plethysticRootSum L m ζ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_plethysticRootSum]
  simp

theorem plethysticRootSum_add (L L' : MvPowerSeries σ ℤ[T;T⁻¹]) (m : ℕ) (ζ : Kˣ) :
    plethysticRootSum (L + L') m ζ = plethysticRootSum L m ζ + plethysticRootSum L' m ζ := by
  ext n
  simp only [coeff_plethysticRootSum, map_add, mul_add, smul_add, sum_add_distrib]

/-- The *root unit* `U_m(t)` at a unit `ζ`, for instance at a root of the cyclotomic polynomial
`Φ_m`: the power series over `K` with constant coefficient `1` and
`log U_m = (m - 1) / (2 m) log δ(t ^ m) - ∑ (m ∤ ℓ), ∑ L_n(ζ ^ ℓ) t ^ (ℓ n) / (ℓ (1 - ζ ^ ℓ))`. -/
noncomputable def plethysticRootUnit (L : MvPowerSeries σ ℤ[T;T⁻¹]) {m : ℕ} (hm : m ≠ 0)
    (ζ : Kˣ) : MvPowerSeries σ K :=
  (PowerSeries.exp K).subst (((m - 1) / (2 * m) : ℚ) •
    expand m hm (logOf (plethysticDiscriminant K L)) - plethysticRootSum L m ζ)

private theorem constantCoeff_log_rootUnit (L : MvPowerSeries σ ℤ[T;T⁻¹]) {m : ℕ} (hm : m ≠ 0)
    (ζ : Kˣ) : constantCoeff (((m - 1) / (2 * m) : ℚ) •
      expand m hm (logOf (plethysticDiscriminant K L)) - plethysticRootSum L m ζ) = 0 := by
  simp

variable (L : MvPowerSeries σ ℤ[T;T⁻¹]) {m : ℕ} (hm : m ≠ 0) (ζ : Kˣ)

@[simp]
theorem constantCoeff_plethysticRootUnit : constantCoeff (plethysticRootUnit L hm ζ) = 1 :=
  (PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_log_rootUnit L hm ζ)
    _).trans (by simp)

/-- The logarithm of the root unit. -/
theorem logOf_plethysticRootUnit : logOf (plethysticRootUnit L hm ζ) =
    ((m - 1) / (2 * m) : ℚ) • expand m hm (logOf (plethysticDiscriminant K L)) -
      plethysticRootSum L m ζ :=
  logOf_subst_exp (constantCoeff_log_rootUnit L hm ζ)

/-- The root unit of a product of admissible series is the product of the root units. -/
theorem plethysticRootUnit_add (L' : MvPowerSeries σ ℤ[T;T⁻¹]) :
    plethysticRootUnit (L + L') hm ζ =
      plethysticRootUnit L hm ζ * plethysticRootUnit L' hm ζ := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [logOf_mul (by simp) (by simp)]
  simp only [logOf_plethysticRootUnit, plethysticDiscriminant_add, plethysticRootSum_add]
  rw [logOf_mul (by simp) (by simp), map_add, smul_add]
  abel

@[simp]
theorem plethysticRootUnit_zero :
    plethysticRootUnit (0 : MvPowerSeries σ ℤ[T;T⁻¹]) hm ζ = 1 := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [logOf_plethysticRootUnit, plethysticDiscriminant_zero, logOf_one, map_zero, smul_zero,
    zero_sub, neg_eq_zero]
  ext n
  simp [coeff_plethysticRootSum]

/-- For `m = 1` the root unit is `1`. -/
@[simp]
theorem plethysticRootUnit_one : plethysticRootUnit L one_ne_zero ζ = 1 := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [logOf_plethysticRootUnit, logOf_one]
  ext n
  simp [coeff_plethysticRootSum]

/-- The root units commute with homomorphisms of the coefficient ring. -/
theorem map_plethysticRootUnit (φ : K →+* K') {ζ : Kˣ}
    (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K)) :
    map φ (plethysticRootUnit L hm ζ) =
      plethysticRootUnit L hm (Units.map (φ : K →* K') ζ) := by
  refine (logOf_inj (by simp) (by simp)).1 ?_
  rw [← map_logOf φ (by simp), logOf_plethysticRootUnit, logOf_plethysticRootUnit, map_sub,
    ← map_plethysticDiscriminant φ, ← map_logOf φ (by simp), ← map_expand]
  congr 1
  · ext n
    simp [map_rat_smul]
  · ext n
    simp only [coeff_map, coeff_plethysticRootSum, map_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hu : IsUnit (1 - (ζ : K) ^ r) := by
      rw [← neg_sub, IsUnit.neg_iff]
      exact Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic
        (TauCeti.isUnit_natCast_of_ne_zero ℚ hm) hζ (mem_filter.1 hr).2
    rw [map_rat_smul, map_mul, hu.map_ringInverse, ← coeff_map, map_adamsExpand (ψ' := 1) (by simp),
      map_map_laurentPolynomial_eval₂, map_pow]
    simp

/-! ### Recognition -/

section Recognition

variable {L} {L' : MvPowerSeries σ ℤ[T;T⁻¹]} [IsDomain K]

/-- If the root units of `L` and `L'` at a primitive `m`-th root of unity `ζ` with `m > 1` agree,
and `L_k = L'_k` for `0 < k < n`, then `L_n(ζ) = L'_n(ζ)`. -/
private theorem eval₂_eq_of_plethysticRootUnit_eq {ζ : Kˣ} (hm1 : 1 < m)
    (hζ : IsPrimitiveRoot (ζ : K) m)
    (h : plethysticRootUnit L hm ζ = plethysticRootUnit L' hm ζ) {n : σ →₀ ℕ} (hn : n ≠ 0)
    (hlt : ∀ k < n, k ≠ 0 → coeff k L = coeff k L') :
    LaurentPolynomial.eval₂ (Int.castRingHom K) ζ (coeff n L) =
      LaurentPolynomial.eval₂ (Int.castRingHom K) ζ (coeff n L') := by
  have hr1 {r : ℕ} (hr : r ∈ n.degree.divisors) (h1 : r ≠ 1) : 1 < (r.toPNat' : ℕ) := by
    have := Nat.pos_of_mem_divisors hr
    rw [PNat.toPNat'_coe this]
    omega
  -- The discriminants contribute only through the `L_k` with `k < n`.
  have hδ : coeff n (expand m hm (logOf (plethysticDiscriminant K L))) =
      coeff n (expand m hm (logOf (plethysticDiscriminant K L'))) := by
    simp only [logOf_plethysticDiscriminant, coeff_expand_polylogSum]
    congr 1
    refine sum_congr rfl fun r hr ↦ congrArg _ ?_
    obtain ⟨hr, hmr⟩ := mem_filter.1 hr
    refine coeff_adamsExpand_congr 1 (hr1 hr ?_) (fun k hk hk0 ↦ ?_) hn
    · rintro rfl
      exact hm1.ne' (Nat.dvd_one.1 hmr)
    · simp only [coeff_plethysticDiscriminantExponent, hlt k hk hk0]
  have hlog := congrArg (fun U ↦ coeff n (logOf U)) h
  simp only [logOf_plethysticRootUnit, map_sub] at hlog
  rw [map_rat_smul (coeff n), map_rat_smul (coeff n), hδ, sub_right_inj,
    coeff_plethysticRootSum, coeff_plethysticRootSum] at hlog
  -- In the sum over `r`, only the term with `r = 1` contains `L_n`.
  have h1 : 1 ∈ n.degree.divisors.filter (¬ m ∣ ·) := mem_filter.2
    ⟨Nat.one_mem_divisors.2 (mt (Finsupp.degree_eq_zero_iff n).1 hn), by
      rw [Nat.dvd_one]; exact hm1.ne'⟩
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single 1 (fun r hr hr1' ↦ by
    rw [coeff_adamsExpand_congr 1 (g := map _ L') (hr1 (mem_filter.1 hr).1 hr1')
      (fun k hk hk0 ↦ by rw [coeff_map, hlt k hk hk0, ← coeff_map]) hn, sub_self])
    fun h ↦ (h h1).elim, sub_eq_zero] at hlog
  have hu : IsUnit (1 - (ζ : K)) := by
    rw [← neg_sub, IsUnit.neg_iff, ← pow_one (ζ : K)]
    exact Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic
      (TauCeti.isUnit_natCast_of_ne_zero ℚ hm) (hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm))
      (by rw [Nat.dvd_one]; exact hm1.ne')
  simpa [hu.ringInverse.mul_right_inj] using hlog

/-- **The root units determine the plethystic coefficients.** If the root units of two families `L`
and `L'` agree at infinitely many roots of unity `ζ ≠ 1`, then `L_n = L'_n` for all `n ≠ 0`. -/
theorem coeff_eq_of_infinite_plethysticRootUnit_eq
    (h : {ζ : Kˣ | ∃ (m : ℕ) (hm : 1 < m), IsPrimitiveRoot (ζ : K) m ∧
      plethysticRootUnit L (Nat.ne_zero_of_lt hm) ζ =
        plethysticRootUnit L' (Nat.ne_zero_of_lt hm) ζ}.Infinite) {n : σ →₀ ℕ} (hn : n ≠ 0) :
    coeff n L = coeff n L' := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
  have := algebraRat.charZero K
  refine RingHom.laurent_eval₂_family_injective (Int.castRingHom K) Int.cast_injective
    (fun ζ : {ζ : Kˣ | ∃ (m : ℕ) (hm : 1 < m), IsPrimitiveRoot (ζ : K) m ∧
      plethysticRootUnit L (Nat.ne_zero_of_lt hm) ζ =
        plethysticRootUnit L' (Nat.ne_zero_of_lt hm) ζ} ↦ (ζ : Kˣ)) (by simpa using h) ?_
  funext ⟨ζ, m, hm, hζ, hU⟩
  exact eval₂_eq_of_plethysticRootUnit_eq (Nat.ne_zero_of_lt hm) hm hζ hU hn ih

/-- **The root units determine the series.** Let `F` and `F'` be admissible power series with
constant coefficient `1` and with plethystic coefficients `L_n(q)` and `L'_n(q)`. If their root
units agree at infinitely many roots of unity `ζ ≠ 1`, then `F = F'`. -/
theorem eq_of_infinite_plethysticRootUnit_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {ψ : ℕ+ →* (R →+* R)} {q : Rˣ} (hq : IsLeftRegular ((q : R) - 1)) {F F' : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) (hF' : constantCoeff F' = 1)
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    (hL' : ∀ n, plethysticCoeff ψ (q : R) F' n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L'))
    (h : {ζ : Kˣ | ∃ (m : ℕ) (hm : 1 < m), IsPrimitiveRoot (ζ : K) m ∧
      plethysticRootUnit L (Nat.ne_zero_of_lt hm) ζ =
        plethysticRootUnit L' (Nat.ne_zero_of_lt hm) ζ}.Infinite) : F = F' := by
  refine (plethysticCoeff_inj ψ hq hF hF').1 (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [plethysticCoeff_zero, plethysticCoeff_zero]
  · rw [hL, hL', coeff_eq_of_infinite_plethysticRootUnit_eq h hn]

end Recognition

end MvPowerSeries
