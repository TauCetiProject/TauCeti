/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Filtration
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.WordSeries.LeftQuotient

/-!
# Units and inverses of word series

A series in noncommuting letters over a ring `R`, not necessarily commutative, is a unit exactly
when its constant coefficient is a unit of `R`. When `f` has zero constant coefficient, the inverse
of `1 - f` is the geometric series `∑ fⁿ`, whose coefficient at a word `w` is a finite sum because
`fⁿ` has no terms of length less than `n`. The inverse of a general series reduces to this case by
dividing by the constant coefficient.

Inverses are written with Mathlib's `Ring.inverse`, which is `0` on non-units.

## Main results

* `TauCeti.WordSeries.inverse_one_sub`: the geometric series.
* `TauCeti.WordSeries.isUnit_iff_isUnit_constantCoeff`: the criterion for units, also
  available as the instance `IsLocalHom constantCoeff`.
* `TauCeti.WordSeries.isLocalHom_map`: changing the coefficients along a homomorphism that reflects
  units reflects units, so it commutes with inverses by Mathlib's `map_ringInverse`.
* `TauCeti.WordSeries.constantCoeff_inverse`: the constant coefficient of an inverse.
* `TauCeti.WordSeries.inverse_eq_inverse_one_sub_mul_C` and `TauCeti.WordSeries.coeff_inverse`: the
  inverse of a general series.
* `TauCeti.WordSeries.inverse_one_sub_sum_smul_X`: the inverse of `1 - ∑ aᵢ xᵢ`, for finitely many
  letters `xᵢ`, has at each word the product of the coefficients `aᵢ` of its letters.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.5,
  p. 196.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1.
* The construction of the inverse and the unit criterion are adapted from the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, file
  `EnumerativeCombinatorics/NoncommutativeSeries/Inverse.lean` by Colin Defant (Apache-2.0):
  `NCPowerSeries.geomLimit`, `NCPowerSeries.coeff_geomLimit_eq`,
  `NCPowerSeries.one_sub_mul_geomLimit`, `NCPowerSeries.geomLimit_mul_one_sub`,
  `NCPowerSeries.exists_converges_geom_mul_eq_one` and
  `NCPowerSeries.isUnit_iff_constantCoeff_ne_zero`.
* `TauCeti.WordSeries.inverse_one_sub_sum_smul_X` generalizes `NCPowerSeries.row_series_system` of
  `EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean` in the same commit, which is
  the case where the `aᵢ` are matrices.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open Finset
open scoped Ring

variable {ι R : Type*}

section Semiring

variable [Semiring R]

/-- A constant series is a unit only if its value is. -/
instance isLocalHom_C : IsLocalHom (C : R →+* WordSeries ι R) :=
  isLocalHom_of_leftInverse constantCoeff constantCoeff_C

/-- The inverse of a constant series is the constant series of the inverse. -/
@[simp] theorem inverse_C (r : R) : (C r : WordSeries ι R)⁻¹ʳ = C r⁻¹ʳ :=
  (map_ringInverse C r).symm

end Semiring

section Ring

variable [Ring R] {f : WordSeries ι R}

/-- The series whose coefficient at a word `w` is that of `∑ fⁿ` over `n ≤ |w|`. When `f` has zero
constant coefficient, this is the geometric series. -/
private def geomSeries (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w => ∑ n ∈ range (w.toList.length + 1), coeff w (f ^ n)

/-- If `f` has zero constant coefficient, `∑ fⁿ` agrees with its `N`-th partial sum on the words of
length less than `N`. -/
private theorem geomSeries_sub_sum_mem_filtration (hf : constantCoeff f = 0) (N : ℕ) :
    geomSeries f - ∑ n ∈ range N, f ^ n ∈ filtration N := by
  refine (mem_filtration _ _).mpr fun w hw => ?_
  rw [coeff_sub, coeff_sum, geomSeries, coeff_mk, sub_eq_zero]
  exact (eventually_constant_sum (fun _ hn => coeff_pow_eq_zero_of_length_lt hf hn) hw).symm

/-- A series which agrees with `1 - f ^ N` on the words of length less than `N`, for every `N`, is
`1` when `f` has zero constant coefficient. -/
private theorem eq_one_of_sub_mem_filtration (hf : constantCoeff f = 0) {g : WordSeries ι R}
    (hg : ∀ N, g - (1 - f ^ N) ∈ filtration N) : g = 1 := by
  refine sub_eq_zero.mp (eq_zero_of_mem_filtration fun N => ?_)
  have hpow : f ^ N ∈ filtration N :=
    (mem_filtration _ _).mpr fun _ => coeff_pow_eq_zero_of_length_lt hf
  simpa only [← sub_add, Submodule.add_mem_iff_left _ hpow] using hg N

/-- `1 - f` as a unit with inverse `∑ fⁿ`, for `f` with zero constant coefficient. -/
private def oneSubUnit (hf : constantCoeff f = 0) : (WordSeries ι R)ˣ where
  val := 1 - f
  inv := geomSeries f
  val_inv := eq_one_of_sub_mem_filtration hf fun N => by
    rw [← mul_neg_geom_sum, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (geomSeries_sub_sum_mem_filtration hf N)
  inv_val := eq_one_of_sub_mem_filtration hf fun N => by
    rw [← geom_sum_mul_neg, ← sub_mul]
    exact Ideal.mul_mem_right _ _ (geomSeries_sub_sum_mem_filtration hf N)

/-- The geometric series: if `f` has zero constant coefficient, then `(1 - f)⁻¹ = ∑ fⁿ`, where the
coefficient at a word `w` only involves the powers with `n ≤ |w|`. -/
theorem inverse_one_sub (hf : constantCoeff f = 0) :
    (1 - f)⁻¹ʳ = mk fun w => ∑ n ∈ range (w.toList.length + 1), coeff w (f ^ n) := by
  simpa only [oneSubUnit, Units.inv_mk, geomSeries] using Ring.inverse_unit (oneSubUnit hf)

/-- If `f` has zero constant coefficient, the coefficient of `(1 - f)⁻¹` at a word `w` is that of
any partial sum of `∑ fⁿ` with more than `|w|` terms. -/
theorem coeff_inverse_one_sub (hf : constantCoeff f = 0) {w : FreeMonoid ι} {N : ℕ}
    (hN : w.toList.length < N) : coeff w (1 - f)⁻¹ʳ = ∑ n ∈ range N, coeff w (f ^ n) := by
  have h := (mem_filtration _ _).mp (geomSeries_sub_sum_mem_filtration hf N) w hN
  rwa [coeff_sub, coeff_sum, sub_eq_zero, geomSeries, ← inverse_one_sub hf] at h

/-- If `f` has unit constant coefficient `c`, then `1 - c⁻¹ f` has zero constant coefficient. -/
theorem constantCoeff_one_sub_C_inverse_mul (hf : IsUnit (constantCoeff f)) :
    constantCoeff (1 - C (constantCoeff f)⁻¹ʳ * f) = 0 := by
  simp [Ring.inverse_mul_cancel _ hf]

/-- A word series with unit constant coefficient is a unit. -/
instance isLocalHom_constantCoeff : IsLocalHom (constantCoeff : WordSeries ι R →+* R) where
  map_nonunit f hf := by
    have h : IsUnit (1 - (1 - C (constantCoeff f)⁻¹ʳ * f)) :=
      (oneSubUnit (constantCoeff_one_sub_C_inverse_mul hf)).isUnit
    rw [sub_sub_cancel] at h
    exact (hf.ringInverse.map C).mul_left_iff.mp h

/-- A word series is a unit exactly when its constant coefficient is a unit. -/
theorem isUnit_iff_isUnit_constantCoeff : IsUnit f ↔ IsUnit (constantCoeff f) :=
  (isUnit_map_iff constantCoeff f).symm

/-- Changing the coefficients along a homomorphism that reflects units reflects units. -/
instance isLocalHom_map {S : Type*} [Semiring S] (φ : R →+* S) [IsLocalHom φ] :
    IsLocalHom (map φ : WordSeries ι R →+* WordSeries ι S) where
  map_nonunit f hf := isUnit_iff_isUnit_constantCoeff.mpr <| .of_map φ _ <| by
    simpa only [constantCoeff_map] using hf.map constantCoeff

/-- The constant coefficient of the inverse is the inverse of the constant coefficient. -/
@[simp] theorem constantCoeff_inverse (f : WordSeries ι R) :
    constantCoeff f⁻¹ʳ = (constantCoeff f)⁻¹ʳ :=
  map_ringInverse _ _

/-- The inverse of a word series `f` with constant coefficient `c` is `(1 - g)⁻¹ c⁻¹`, where
`g = 1 - c⁻¹ f`. If `c` is not a unit, both sides are `0`. -/
theorem inverse_eq_inverse_one_sub_mul_C (f : WordSeries ι R) :
    f⁻¹ʳ = (1 - (1 - C (constantCoeff f)⁻¹ʳ * f))⁻¹ʳ * C (constantCoeff f)⁻¹ʳ := by
  rw [sub_sub_cancel]
  by_cases hf : IsUnit (constantCoeff f)
  · have hc : IsUnit (C (constantCoeff f)⁻¹ʳ : WordSeries ι R) := hf.ringInverse.map C
    rw [Ring.inverse_mul (.inl hc), Ring.inverse_mul_cancel_right _ _ hc]
  · simp [Ring.inverse_non_unit _ hf,
      Ring.inverse_non_unit f (mt isUnit_iff_isUnit_constantCoeff.mp hf)]

/-- The coefficient at a word `w` of the inverse of a word series `f` with constant coefficient `c`
is `(∑ ⟨gⁿ, w⟩) c⁻¹`, where `g = 1 - c⁻¹ f`, `⟨gⁿ, w⟩` is the coefficient of `gⁿ` at `w` and the sum
is over `n ≤ |w|`. If `c` is not a unit, both sides are `0`. -/
theorem coeff_inverse (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w f⁻¹ʳ = (∑ n ∈ range (w.toList.length + 1),
      coeff w ((1 - C (constantCoeff f)⁻¹ʳ * f) ^ n)) * (constantCoeff f)⁻¹ʳ := by
  rw [inverse_eq_inverse_one_sub_mul_C, coeff_mul_C]
  by_cases hf : IsUnit (constantCoeff f)
  · rw [coeff_inverse_one_sub (constantCoeff_one_sub_C_inverse_mul hf) (Nat.lt_succ_self _)]
  · simp [Ring.inverse_non_unit _ hf]

/-- Let `a` be a family of elements of `R` indexed by the letters, zero outside a finite set `s` of
letters. The inverse of `1 - ∑ aᵢ xᵢ` is the series whose coefficient at a word `i₁ ⋯ iₙ` is the
product `a_{i₁} ⋯ a_{iₙ}`. -/
theorem inverse_one_sub_sum_smul_X (a : ι → R) {s : Finset ι} (ha : ∀ i ∉ s, a i = 0) :
    (1 - ∑ i ∈ s, a i • X i)⁻¹ʳ = (mk (FreeMonoid.lift a) : WordSeries ι R) := by
  classical
  have h₁ : constantCoeff (1 - ∑ i ∈ s, a i • X i : WordSeries ι R) = 1 := by
    simp [constantCoeff_apply]
  have hquot (i : ι) : leftQuotient (.of i) (1 - ∑ i ∈ s, a i • X i)⁻¹ʳ =
      a i • (1 - ∑ i ∈ s, a i • X i : WordSeries ι R)⁻¹ʳ := by
    have hi : (if i ∈ s then a i • (1 : WordSeries ι R) else 0) = a i • 1 := by
      split_ifs with h <;> simp [ha, h]
    simp [leftQuotient_of_inverse, h₁, hi]
  ext w
  induction w using FreeMonoid.inductionOn' with
  | one => simp [← constantCoeff_apply, h₁]
  | of_mul i w ih => simp [← coeff_leftQuotient, hquot, ih]

end Ring

/-- Over a division ring, a word series is a unit exactly when its constant coefficient is
nonzero. -/
@[simp] theorem isUnit_iff_constantCoeff_ne_zero [DivisionRing R] {f : WordSeries ι R} :
    IsUnit f ↔ constantCoeff f ≠ 0 :=
  isUnit_iff_isUnit_constantCoeff.trans isUnit_iff_ne_zero

end TauCeti.WordSeries
