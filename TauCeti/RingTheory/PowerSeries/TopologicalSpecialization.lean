/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.Localization.RegularFraction
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic

/-!
# The topological specialization of rational series

Motivic zeta functions of matroids are rational series in `T` over `ℤ[q, q⁻¹]`, with denominators
the products of factors `1 - q ^ b T ^ a`, `a ≠ 0`. The topological zeta function is their
specialization at `q = 1`, `T = q ^ (-s)`, under which

`(q - 1) q ^ b T ^ a / (1 - q ^ b T ^ a) ↦ 1 / (a s - b)`.

Both the numerator and the denominator vanish at `q = 1`, so this is not an evaluation. This file
constructs it algebraically, as a ring homomorphism into `ℚ(s)`. Substitute `q = 1 + h` and
`T = (1 + h) ^ (-s)`, a binomial series in `h` with coefficients in `ℚ(s)`. This sends polynomials
in `T` to power series in `h` (`TauCeti.expansionAtOne`), and `q ^ b T ^ a` to
`(1 + h) ^ (b - a s)`. The expansion of `1 - q ^ b T ^ a` has leading term `(a s - b) h ≠ 0`, so it
is a non-zero-divisor. A rational series `P / D` is called regular if the expansion of `D` divides
that of `P`. The regular rational series form a subring of `ℤ[q, q⁻¹]⟦T⟧`, on which the quotient of
the expansions does not depend on the presentation `P / D`
(`RingHom.regularFractionsMap`). The specialization is its constant term in `h`.

Here `q` is `LaurentPolynomial.T 1`, and `T` is the variable of the polynomials and power series.

## Main definitions

* `TauCeti.expansionAtOne`: the substitution `q = 1 + h`, `T = (1 + h) ^ (-s)` in polynomials.
* `TauCeti.zetaDenominators`: the products of the factors `1 - q ^ b T ^ a` with `a ≠ 0`.
* `TauCeti.regularRationalSeries`: the subring of regular rational series.
* `TauCeti.topologicalSpecialization`: the specialization on this subring.

## Main results

* `TauCeti.zetaDenominators_le_iff`: a submonoid contains the denominators exactly when it contains
  the factors `1 - q ^ b T ^ a` with `a ≠ 0`.
* `TauCeti.topologicalSpecialization_eq_constantCoeff`: the value from any presentation `P / D`.
* `TauCeti.topologicalSpecialization_C`, `TauCeti.topologicalSpecialization_X`: a constant series is
  evaluated at `q = 1`, and `T` is sent to `1`.
* `TauCeti.topologicalSpecialization_of_one_sub_mul_eq`: the value `1 / (a s - b)` of
  `(q - 1) q ^ b T ^ a / (1 - q ^ b T ^ a)`.

## References

* A. Chambert-Loir, J. Nicaise and J. Sebag, *Motivic Integration*, Progress in Mathematics 325,
  Birkhäuser 2018, Chapter 7, Proposition 3.1.4.
* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, §7.
-/

public section

open scoped nonZeroDivisors PowerSeries Polynomial LaurentPolynomial
open PowerSeries (binomialSeries)

namespace TauCeti

/-- The expansion at `q = 1` of a polynomial in `T` over `ℤ[q, q⁻¹]` along `T = q ^ (-s)`: the
ring homomorphism to `ℚ(s)⟦h⟧` substituting `q = 1 + h` and `T = (1 + h) ^ (-s)`. -/
noncomputable def expansionAtOne : ℤ[T;T⁻¹][X] →+* (RatFunc ℚ)⟦X⟧ :=
  Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom _)
      (PowerSeries.isUnit_binomialSeries (1 : RatFunc ℚ)).unit)
    (binomialSeries (RatFunc ℚ) (-RatFunc.X : RatFunc ℚ))

/-- The expansion at `q = 1` of `T` is `(1 + h) ^ (-s)`. -/
@[simp] theorem expansionAtOne_X :
    expansionAtOne Polynomial.X = binomialSeries (RatFunc ℚ) (-RatFunc.X : RatFunc ℚ) := by
  rw [expansionAtOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The expansion at `q = 1` of `q ^ b` is `(1 + h) ^ b`. -/
@[simp] theorem expansionAtOne_C_T (b : ℤ) :
    expansionAtOne (Polynomial.C (LaurentPolynomial.T b)) =
      binomialSeries (RatFunc ℚ) (b : RatFunc ℚ) := by
  rw [expansionAtOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    ← PowerSeries.binomialPow_intCast (R := RatFunc ℚ) (by simp), IsUnit.unit_spec,
    PowerSeries.binomialSeries_one, PowerSeries.binomialPow_one_add_X]

/-- The expansion at `q = 1` of the monomial `q ^ b T ^ a` is `(1 + h) ^ (b - a s)`. -/
theorem expansionAtOne_C_T_mul_X_pow (b : ℤ) (a : ℕ) :
    expansionAtOne (Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a) =
      binomialSeries (RatFunc ℚ) ((b : RatFunc ℚ) - (a : RatFunc ℚ) * RatFunc.X) := by
  rw [map_mul, map_pow, expansionAtOne_C_T, expansionAtOne_X,
    ← PowerSeries.binomialSeries_nsmul, nsmul_eq_mul, ← PowerSeries.binomialSeries_add, mul_neg,
    sub_eq_add_neg]

/-- The constant term of the expansion of a Laurent polynomial in `q` is its value at `q = 1`. -/
theorem constantCoeff_expansionAtOne_C (c : ℤ[T;T⁻¹]) :
    PowerSeries.constantCoeff (expansionAtOne (Polynomial.C c)) =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) 1 c := by
  rw [expansionAtOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    _root_.LaurentPolynomial.hom_eval₂]
  have hf : PowerSeries.constantCoeff.comp (Int.castRingHom (RatFunc ℚ)⟦X⟧) =
      Int.castRingHom (RatFunc ℚ) := RingHom.ext_int _ _
  have hx : Units.map ((PowerSeries.constantCoeff : (RatFunc ℚ)⟦X⟧ →+* RatFunc ℚ) :
      (RatFunc ℚ)⟦X⟧ →* RatFunc ℚ) (PowerSeries.isUnit_binomialSeries (1 : RatFunc ℚ)).unit = 1 :=
    Units.ext <| by
      rw [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_ofClass,
        PowerSeries.binomialSeries_constantCoeff, Units.val_one]
  rw [hf, hx]

/-- The denominators of motivic zeta functions: the multiplicative monoid generated by the
polynomials `1 - q ^ b T ^ a` with `a ≠ 0`. -/
noncomputable def zetaDenominators : Submonoid ℤ[T;T⁻¹][X] :=
  Submonoid.closure {D | ∃ (a : ℕ) (b : ℤ), a ≠ 0 ∧
    D = 1 - Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a}

/-- The generators `1 - q ^ b T ^ a`, `a ≠ 0`, of the monoid of denominators belong to it. -/
theorem one_sub_mem_zetaDenominators {a : ℕ} (ha : a ≠ 0) (b : ℤ) :
    1 - Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a ∈ zetaDenominators :=
  Submonoid.subset_closure ⟨a, b, ha, rfl⟩

/-- The monoid of denominators is the least submonoid containing the factors `1 - q ^ b T ^ a` with
`a ≠ 0`. -/
theorem zetaDenominators_le_iff {S : Submonoid ℤ[T;T⁻¹][X]} :
    zetaDenominators ≤ S ↔ ∀ (a : ℕ) (b : ℤ), a ≠ 0 →
      1 - Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a ∈ S := by
  refine ⟨fun h a b ha ↦ h (one_sub_mem_zetaDenominators ha b), fun h ↦ Submonoid.closure_le.2 ?_⟩
  rintro _ ⟨a, b, ha, rfl⟩
  exact SetLike.mem_coe.2 (h a b ha)

/-- The expansions at `q = 1` of the denominators are non-zero-divisors: that of `1 - q ^ b T ^ a`
has linear coefficient `a s - b`. -/
theorem zetaDenominators_le_comap :
    zetaDenominators ≤ ((RatFunc ℚ)⟦X⟧)⁰.comap expansionAtOne := by
  refine zetaDenominators_le_iff.2 fun a b ha ↦ Submonoid.mem_comap.2 <|
    mem_nonZeroDivisors_of_ne_zero fun h ↦
      RatFunc.natCast_mul_X_sub_intCast_ne_zero (K := ℚ) ha b ?_
  rw [map_sub, map_one, expansionAtOne_C_T_mul_X_pow] at h
  simpa [sub_eq_zero] using congrArg (PowerSeries.coeff 1) h

/-- The subring of `ℤ[q, q⁻¹]⟦T⟧` of the rational series `P / D` with `D` a product of factors
`1 - q ^ b T ^ a`, `a ≠ 0`, whose expansion at `q = 1` along `T = q ^ (-s)` has no pole at `h = 0`:
the expansion of `D` divides that of `P`. -/
noncomputable def regularRationalSeries : Subring ℤ[T;T⁻¹]⟦X⟧ :=
  expansionAtOne.regularFractions Polynomial.coeToPowerSeries.ringHom zetaDenominators

/-- A series is a regular rational series when it is a fraction `P / D` for which the expansion of
`D` at `q = 1` divides that of `P`. -/
theorem mem_regularRationalSeries {f : ℤ[T;T⁻¹]⟦X⟧} :
    f ∈ regularRationalSeries ↔ ∃ D ∈ zetaDenominators, ∃ P : ℤ[T;T⁻¹][X],
      (D : ℤ[T;T⁻¹]⟦X⟧) * f = P ∧ expansionAtOne D ∣ expansionAtOne P := by
  simp only [regularRationalSeries, RingHom.mem_regularFractions,
    Polynomial.coeToPowerSeries.ringHom_apply]

/-- Polynomials in `T` are regular rational series. -/
theorem coe_mem_regularRationalSeries (P : ℤ[T;T⁻¹][X]) :
    (P : ℤ[T;T⁻¹]⟦X⟧) ∈ regularRationalSeries :=
  mem_regularRationalSeries.2 ⟨1, one_mem _, P, by simp, by simp⟩

/-- Constant series are regular rational series. -/
theorem C_mem_regularRationalSeries (c : ℤ[T;T⁻¹]) :
    PowerSeries.C c ∈ regularRationalSeries := by
  simpa using coe_mem_regularRationalSeries (Polynomial.C c)

/-- The variable `T` is a regular rational series. -/
theorem X_mem_regularRationalSeries : PowerSeries.X ∈ regularRationalSeries := by
  simpa using coe_mem_regularRationalSeries Polynomial.X

/-- The inclusion of the polynomials in `T` into the power series, as a ring homomorphism, is
injective. -/
private theorem coeToPowerSeries_ringHom_injective : Function.Injective
    (Polynomial.coeToPowerSeries.ringHom : ℤ[T;T⁻¹][X] →+* ℤ[T;T⁻¹]⟦X⟧) := fun P Q h ↦
  Polynomial.coe_injective _ (by simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using h)

/-- The topological specialization `q = 1`, `T = q ^ (-s)` of regular rational series, with values
in `ℚ(s)`: the constant term in `h` of the expansion under `q = 1 + h`, `T = (1 + h) ^ (-s)`. -/
noncomputable def topologicalSpecialization : regularRationalSeries →+* RatFunc ℚ :=
  PowerSeries.constantCoeff.comp (RingHom.regularFractionsMap coeToPowerSeries_ringHom_injective
    zetaDenominators_le_comap)

/-- The topological specialization of `P / D` is the constant term of the quotient `g` of the
expansions of `P` and `D`, for any presentation of the series as such a fraction. -/
theorem topologicalSpecialization_eq_constantCoeff {f : ℤ[T;T⁻¹]⟦X⟧}
    (hf : f ∈ regularRationalSeries) {D P : ℤ[T;T⁻¹][X]} (hD : D ∈ zetaDenominators)
    (h : (D : ℤ[T;T⁻¹]⟦X⟧) * f = P) {g : (RatFunc ℚ)⟦X⟧}
    (hg : expansionAtOne D * g = expansionAtOne P) :
    topologicalSpecialization ⟨f, hf⟩ = PowerSeries.constantCoeff g :=
  congrArg PowerSeries.constantCoeff ((RingHom.regularFractionsMap_eq_iff _ _ hD
    (by simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using h)).2 hg)

/-- The topological specialization of a polynomial in `T` is the constant term of its expansion. -/
theorem topologicalSpecialization_coe (P : ℤ[T;T⁻¹][X]) (h) :
    topologicalSpecialization ⟨P, h⟩ = PowerSeries.constantCoeff (expansionAtOne P) :=
  topologicalSpecialization_eq_constantCoeff h (D := 1) (P := P) (one_mem _) (by simp) (by simp)

/-- The topological specialization of a constant series is its value at `q = 1`. -/
@[simp] theorem topologicalSpecialization_C (c : ℤ[T;T⁻¹]) (h) :
    topologicalSpecialization ⟨PowerSeries.C c, h⟩ =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) 1 c := by
  rw [← constantCoeff_expansionAtOne_C, ← topologicalSpecialization_coe _
    (coe_mem_regularRationalSeries _)]
  simp only [Polynomial.coe_C]

/-- The topological specialization sends `T` to `1`. -/
@[simp] theorem topologicalSpecialization_X (h) :
    topologicalSpecialization ⟨PowerSeries.X, h⟩ = 1 := by
  have := topologicalSpecialization_coe _ (coe_mem_regularRationalSeries Polynomial.X)
  simp only [Polynomial.coe_X] at this
  rw [this, expansionAtOne_X, PowerSeries.binomialSeries_constantCoeff]

/-- The quotient of the expansions of `(q - 1) q ^ b T ^ a` and `1 - q ^ b T ^ a` is a power series
in `h`, with constant term `1 / (a s - b)`. -/
private theorem exists_mul_eq {a : ℕ} (ha : a ≠ 0) (b : ℤ) :
    ∃ g : (RatFunc ℚ)⟦X⟧,
      expansionAtOne (1 - Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a) * g =
        expansionAtOne (Polynomial.C (LaurentPolynomial.T 1 - 1) *
          (Polynomial.C (LaurentPolynomial.T b) * Polynomial.X ^ a)) ∧
      PowerSeries.constantCoeff g = 1 / ((a : RatFunc ℚ) * RatFunc.X - (b : RatFunc ℚ)) := by
  set c : RatFunc ℚ := (b : RatFunc ℚ) - (a : RatFunc ℚ) * RatFunc.X with hc
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ binomialSeries (RatFunc ℚ) c - 1 :=
    PowerSeries.X_dvd_iff.2 (by simp)
  have hu0 : PowerSeries.constantCoeff u = c := by
    have := congrArg (PowerSeries.coeff 1) hu
    rw [← zero_add 1, PowerSeries.coeff_succ_X_mul] at this
    simpa [PowerSeries.coeff_one] using this.symm
  have hc0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [hu0, hc, sub_ne_zero]
    exact (sub_ne_zero.1 (RatFunc.natCast_mul_X_sub_intCast_ne_zero ha b)).symm
  have h1 : expansionAtOne (Polynomial.C (LaurentPolynomial.T 1 - 1)) = PowerSeries.X := by
    rw [map_sub, map_sub, expansionAtOne_C_T, map_one, map_one, Int.cast_one,
      PowerSeries.binomialSeries_one, add_sub_cancel_left]
  refine ⟨-(binomialSeries (RatFunc ℚ) c * u⁻¹), ?_, ?_⟩
  · rw [map_sub, map_one, map_mul _ (Polynomial.C _) (_ * _), h1, expansionAtOne_C_T_mul_X_pow,
      ← hc]
    linear_combination (binomialSeries (RatFunc ℚ) c * u⁻¹) * hu +
      PowerSeries.X * binomialSeries (RatFunc ℚ) c * PowerSeries.mul_inv_cancel u hc0
  · rw [map_neg, map_mul, PowerSeries.constantCoeff_inv, hu0,
      PowerSeries.binomialSeries_constantCoeff, one_mul, ← inv_neg, hc, neg_sub, one_div]

section Factor

variable {f : ℤ[T;T⁻¹]⟦X⟧} {a : ℕ} {b : ℤ}

/-- The series `(q - 1) q ^ b T ^ a / (1 - q ^ b T ^ a)`, for `a ≠ 0`, is a regular rational
series. -/
theorem mem_regularRationalSeries_of_one_sub_mul_eq (ha : a ≠ 0)
    (h : (1 - PowerSeries.C (LaurentPolynomial.T b) * PowerSeries.X ^ a) * f =
      PowerSeries.C (LaurentPolynomial.T 1 - 1) *
        (PowerSeries.C (LaurentPolynomial.T b) * PowerSeries.X ^ a)) :
    f ∈ regularRationalSeries := by
  obtain ⟨g, hg, -⟩ := exists_mul_eq ha b
  exact mem_regularRationalSeries.2 ⟨_, one_sub_mem_zetaDenominators ha b, _, by simpa using h,
    Dvd.intro _ hg⟩

/-- The topological specialization of `(q - 1) q ^ b T ^ a / (1 - q ^ b T ^ a)`, for `a ≠ 0`, is
`1 / (a s - b)`. -/
theorem topologicalSpecialization_of_one_sub_mul_eq (ha : a ≠ 0)
    (h : (1 - PowerSeries.C (LaurentPolynomial.T b) * PowerSeries.X ^ a) * f =
      PowerSeries.C (LaurentPolynomial.T 1 - 1) *
        (PowerSeries.C (LaurentPolynomial.T b) * PowerSeries.X ^ a)) (hf) :
    topologicalSpecialization ⟨f, hf⟩ = 1 / ((a : RatFunc ℚ) * RatFunc.X - (b : RatFunc ℚ)) := by
  obtain ⟨g, hg, hg'⟩ := exists_mul_eq ha b
  rw [← hg']
  exact topologicalSpecialization_eq_constantCoeff _ (one_sub_mem_zetaDenominators ha b)
    (by simpa using h) hg

end Factor

end TauCeti
