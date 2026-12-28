/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant, The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Rational
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.RingTheory.Derivation.IntermediateField
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental

/-!
# The degree of an algebraic power series

Let `K` be a field. The *degree* `PowerSeries.algDegree f` of a power series `f` over `K` is the
degree of its minimal polynomial over the field `K(X)` of rational functions, inside the field
`K⸨X⸩` of Laurent series. It is positive exactly when `f` is algebraic, and it is then the least
degree in `Y` of a nonzero polynomial `P(X, Y)` with `P(X, f) = 0`. The series of degree `1` are the
rational ones, and the Catalan series has degree `2`.

The degree is also the dimension of the field `K(X)(f)` over `K(X)`, so more than `algDegree f`
series in `K(X)(f)` are linearly dependent over `K[X]`. This applies to the derivatives of an
algebraic series `f`, which all lie in `K(X)(f)`: if `P(X, f) = 0`, then
`P_Y(X, f) f' = - P_X(X, f)`, and `P` can be chosen with `P_Y(X, f) ≠ 0`. This choice is possible in
every characteristic, because a power series algebraic over `K(X)` is separable over `K(X)`
(`PowerSeries.isSeparable_coe_iff`).

## Main definitions

* `PowerSeries.algDegree f`: the degree of `f` over `K(X)`, equal to `0` if `f` is transcendental.

## Main results

* `PowerSeries.algDegree_pos_iff`: the degree is positive iff `f` is algebraic.
* `PowerSeries.algDegree_eq_finrank`: the degree of `f` is the degree of `K(X)(f)` over `K(X)`.
* `PowerSeries.algDegree_le_natDegree`, `PowerSeries.exists_natDegree_eq_algDegree`: the degree of
  an algebraic series is the least degree in `Y` of a nonzero `P(X, Y)` with `P(X, f) = 0`.
* `PowerSeries.algDegree_eq_one_iff`: the series of degree `1` are the rational series.
* `PowerSeries.algDegree_map_catalanSeries`: the Catalan series has degree `2` over every field.
* `PowerSeries.not_linearIndependent_of_coe_mem_adjoin`: more than `algDegree f` series in
  `K(X)(f)` are linearly dependent over `K[X]`.
* `PowerSeries.iterate_derivative_mem_adjoin`: all derivatives of an algebraic series `f` lie in
  `K(X)(f)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press, 2023,
  Definition 6.1.1, (6.12) and the proof of Theorem 6.4.6.

Adapted from C. Defant's formalization in AxiomMath/EnumerativeCombinatorics
(<https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache-2.0, commit
21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), `EnumerativeCombinatorics/AlgebraicSeries/Basic.lean` and
`EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean`. There the degree is defined as
the least degree of an annihilating polynomial, and the derivatives are treated in characteristic
`0` and in characteristic at least the degree.
-/

public section

open scoped IntermediateField LaurentSeries Polynomial RatFunc

namespace PowerSeries

variable {K : Type*} [Field K] {f : K⟦X⟧}

/-! ### The degree -/

/-- The degree of a power series `f` over a field `K`: the degree of the minimal polynomial of `f`
over the field `K(X)`, inside the field `K⸨X⸩` of Laurent series. It is `0` if `f` is
transcendental. -/
noncomputable def algDegree (f : K⟦X⟧) : ℕ :=
  (minpoly K⟮X⟯ (f : K⸨X⸩)).natDegree

/-- The degree of a power series is the degree of its minimal polynomial over `K(X)`. -/
theorem algDegree_def (f : K⟦X⟧) : algDegree f = (minpoly K⟮X⟯ (f : K⸨X⸩)).natDegree :=
  (rfl)

/-- The degree of a power series is positive if and only if the series is algebraic. -/
@[simp]
theorem algDegree_pos_iff : 0 < algDegree f ↔ IsAlgebraic K[X] f := by
  rw [algDegree_def, ← isAlgebraic_coe_iff, isAlgebraic_iff_isIntegral]
  refine ⟨fun h ↦ ?_, minpoly.natDegree_pos⟩
  by_contra hf
  simp [minpoly.eq_zero hf] at h

/-- The degree of a power series is `0` if and only if the series is transcendental. -/
@[simp]
theorem algDegree_eq_zero_iff : algDegree f = 0 ↔ Transcendental K[X] f := by
  rw [Transcendental, ← algDegree_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- The degree of a power series `f` is the degree of the field `K(X)(f)` over `K(X)`. If `f` is
transcendental, both are `0`. -/
theorem algDegree_eq_finrank (f : K⟦X⟧) :
    algDegree f = Module.finrank K⟮X⟯ K⟮X⟯⟮(f : K⸨X⸩)⟯ :=
  (IntermediateField.finrank_adjoin_simple _).symm

/-- If `P(X, f) = 0` for a nonzero polynomial `P(X, Y)`, then the degree of `f` is at most the
degree of `P` in `Y`. -/
theorem algDegree_le_natDegree {P : K[X][X]} (hP : P ≠ 0) (hPf : Polynomial.aeval f P = 0) :
    algDegree f ≤ P.natDegree := by
  have hinj := IsFractionRing.injective K[X] K⟮X⟯
  rw [algDegree_def, ← Polynomial.natDegree_map_eq_of_injective hinj P]
  refine Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_)
    ((Polynomial.map_ne_zero_iff hinj).mpr hP)
  rw [Polynomial.aeval_map_algebraMap, ← coe_aeval_polynomial_powerSeries, hPf, map_zero]

/-- An algebraic series `f` is a root of a nonzero polynomial `P(X, Y)` whose degree in `Y` is the
degree of `f`. -/
theorem exists_natDegree_eq_algDegree (hf : IsAlgebraic K[X] f) :
    ∃ P : K[X][X], P ≠ 0 ∧ Polynomial.aeval f P = 0 ∧ P.natDegree = algDegree f := by
  -- Clear the denominators of the minimal polynomial.
  let P := IsLocalization.integerNormalization (nonZeroDivisors K[X]) (minpoly K⟮X⟯ (f : K⸨X⸩))
  have hP : P ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr
    (minpoly.ne_zero (isAlgebraic_coe_iff.mpr hf).isIntegral)
  have hPf : Polynomial.aeval f P = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [coe_aeval_polynomial_powerSeries, map_zero]
    exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval _ _)
  refine ⟨P, hP, hPf, (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_).antisymm
    (algDegree_le_natDegree hP hPf)⟩
  exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff _ _).mpr
    (Polynomial.coeff_eq_zero_of_natDegree_lt hn)

/-- The power series of degree `1` are the rational ones. -/
@[simp]
theorem algDegree_eq_one_iff : algDegree f = 1 ↔ IsRational f := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ (algDegree_pos_iff.mpr h.isAlgebraic)⟩
  · obtain ⟨P, hP, hPf, hdeg⟩ :=
      exists_natDegree_eq_algDegree (algDegree_pos_iff.mp (h ▸ Nat.one_pos))
    rw [h] at hdeg
    refine isRational_iff_exists_ne_zero.mpr ⟨-P.coeff 0, P.coeff 1, ?_, ?_⟩
    · rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP
    · rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le] at hPf
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_polynomial_powerSeries] at hPf
      rw [Polynomial.coe_neg, mul_comm]
      exact eq_neg_of_add_eq_zero_left hPf
  · obtain ⟨P, Q, hQ, hPQ⟩ := isRational_iff_exists_ne_zero.mp h
    refine (algDegree_le_natDegree (P := Polynomial.C Q * Polynomial.X + Polynomial.C (-P))
      (fun h0 ↦ hQ ?_) ?_).trans Polynomial.natDegree_linear_le
    · simpa [Polynomial.coeff_C] using congrArg (fun p : K[X][X] ↦ p.coeff 1) h0
    · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_polynomial_powerSeries, Polynomial.coe_neg]
      rw [mul_comm, hPQ, add_neg_cancel]

/-- Let `f` be an algebraic series. More than `algDegree f` power series that lie in the field
`K(X)(f)` are linearly dependent over `K[X]`. -/
theorem not_linearIndependent_of_coe_mem_adjoin (hf : IsAlgebraic K[X] f) {ι : Type*} [Fintype ι]
    (hι : algDegree f < Fintype.card ι) {v : ι → K⟦X⟧} (hv : ∀ i, (v i : K⸨X⸩) ∈ K⟮X⟯⟮(f : K⸨X⸩)⟯) :
    ¬ LinearIndependent K[X] v := by
  intro hli
  -- The underlying map of this linear map is the canonical inclusion `K⟦X⟧ → K⸨X⸩`.
  let e := (IsScalarTower.toAlgHom K[X] K⟦X⟧ K⸨X⸩).toLinearMap
  have h : LinearIndependent K⟮X⟯ fun i ↦ (v i : K⸨X⸩) :=
    (LinearIndependent.iff_fractionRing K[X] K⟮X⟯).mp
      (hli.map' e (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective K⟦X⟧ K⸨X⸩)))
  exact (h.fintype_card_le_natDegree_minpoly (isAlgebraic_coe_iff.mpr hf).isIntegral hv).not_gt hι

/-! ### Derivatives -/

/-- A power series is separable over the field `K(X)`, inside the field `K⸨X⸩` of Laurent series, if
and only if it is algebraic over `K[X]`. The characteristic of `K` is arbitrary. -/
@[simp]
theorem isSeparable_coe_iff : IsSeparable K⟮X⟯ (f : K⸨X⸩) ↔ IsAlgebraic K[X] f := by
  refine ⟨fun h ↦ isAlgebraic_coe_iff.mp h.isIntegral.isAlgebraic, fun h ↦ ?_⟩
  obtain ⟨P, hP, hP'⟩ := exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic h
  refine TauCeti.isSeparable_of_aeval_derivative_ne_zero
    (p := P.map (algebraMap K[X] K⟮X⟯)) ?_ ?_
  · rw [Polynomial.aeval_map_algebraMap, ← coe_aeval_polynomial_powerSeries, hP, map_zero]
  · rw [Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
      ← coe_aeval_polynomial_powerSeries]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hP'

/-- Let `L` be a field with `K(X) ⊆ L ⊆ K⸨X⸩`. If an algebraic series lies in `L`, then so does its
derivative. -/
theorem coe_derivative_mem_of_isAlgebraic (hf : IsAlgebraic K[X] f)
    {L : IntermediateField K⟮X⟯ K⸨X⸩} (hfL : (f : K⸨X⸩) ∈ L) : ((d⁄dX f : K⟦X⟧) : K⸨X⸩) ∈ L := by
  rw [coe_derivative, ← TauCeti.laurentSeriesAlgebraDerivation_apply]
  refine (TauCeti.laurentSeriesAlgebraDerivation K).apply_mem_of_isSeparable (fun r ↦ ?_) hfL
    (isSeparable_coe_iff.mpr hf)
  rw [TauCeti.laurentSeriesAlgebraDerivation_apply,
    TauCeti.LaurentSeries.derivative_algebraMap_ratFunc]
  exact L.algebraMap_mem _

/-- Every iterated derivative of an algebraic series `f` lies in the field `K(X)(f)`, over a field
of any characteristic. -/
theorem iterate_derivative_mem_adjoin (hf : IsAlgebraic K[X] f) (i : ℕ) :
    (((d⁄dX)^[i] f : K⟦X⟧) : K⸨X⸩) ∈ K⟮X⟯⟮(f : K⸨X⸩)⟯ := by
  suffices h : IsAlgebraic K[X] ((d⁄dX)^[i] f) ∧
      (((d⁄dX)^[i] f : K⟦X⟧) : K⸨X⸩) ∈ K⟮X⟯⟮(f : K⸨X⸩)⟯ from h.2
  induction i with
  | zero => exact ⟨hf, IntermediateField.mem_adjoin_simple_self _ _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨isAlgebraic_derivative ih.1, coe_derivative_mem_of_isAlgebraic ih.1 ih.2⟩

/-! ### The Catalan series -/

/-- The Catalan series is not rational over any field. -/
theorem not_isRational_map_catalanSeries (K : Type*) [Field K] :
    ¬ IsRational (map (Nat.castRingHom K) catalanSeries) := by
  rw [isRational_iff_exists_ne_zero]
  rintro ⟨P, Q, hQ, h⟩
  have hrel : Polynomial.X * P ^ 2 + Q ^ 2 = P * Q := by
    apply Polynomial.coe_injective K
    push_cast
    rw [← h]
    linear_combination (Q : K⟦X⟧) ^ 2 * X_mul_map_catalanSeries_sq_sub_add_one K
  have hP : P ≠ 0 := by
    rintro rfl
    simp [hQ] at hrel
  have h₁ : (Polynomial.X * P ^ 2).natDegree = 2 * P.natDegree + 1 := by
    rw [Polynomial.natDegree_X_mul (pow_ne_zero 2 hP), Polynomial.natDegree_pow]
  have h₂ : (Q ^ 2).natDegree = 2 * Q.natDegree := Polynomial.natDegree_pow Q 2
  have h₃ : (P * Q).natDegree = P.natDegree + Q.natDegree := Polynomial.natDegree_mul hP hQ
  rw [← hrel] at h₃
  -- One of `X P²` and `Q²` has larger degree than the other and than `P Q`.
  rcases le_or_gt Q.natDegree P.natDegree with hle | hlt
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)] at h₃
    omega
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)] at h₃
    omega

/-- The Catalan series, a root of `X Y² - Y + 1`, has degree `2` over every field. -/
theorem algDegree_map_catalanSeries (K : Type*) [Field K] :
    algDegree (map (Nat.castRingHom K) catalanSeries) = 2 := by
  let P : K[X][X] := Polynomial.C Polynomial.X * Polynomial.X ^ 2 +
    Polynomial.C (-1) * Polynomial.X + Polynomial.C 1
  have hP : P ≠ 0 := fun h0 ↦ by
    simpa [P] using congrArg (fun p : K[X][X] ↦ p.coeff 0) h0
  have hPC : Polynomial.aeval (map (Nat.castRingHom K) catalanSeries) P = 0 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_polynomial_powerSeries, Polynomial.coe_X, map_neg, map_one]
    linear_combination X_mul_map_catalanSeries_sq_sub_add_one K
  have hle : algDegree _ ≤ 2 :=
    (algDegree_le_natDegree hP hPC).trans Polynomial.natDegree_quadratic_le
  have hpos : 0 < algDegree _ := algDegree_pos_iff.mpr ⟨P, hP, hPC⟩
  have hne : algDegree _ ≠ 1 := algDegree_eq_one_iff.not.mpr (not_isRational_map_catalanSeries K)
  omega

section Examples

/-- The degree counts `Y` only: `(1 - 2 X)⁻¹ = ∑ 2ⁿ Xⁿ` has degree `1`, although its annihilator
`(1 - 2 X) Y - 1` has total degree `2`. -/
example : algDegree (mk ((2 : ℚ) ^ ·)) = 1 :=
  algDegree_eq_one_iff.mpr (isRational_mk_pow 2)

/-- The exponential series is transcendental, so its degree is `0`. -/
example : algDegree (exp ℚ) = 0 :=
  algDegree_eq_zero_iff.mpr (transcendental_exp ℚ)

end Examples

end PowerSeries
