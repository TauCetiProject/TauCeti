/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.LocalRing.ResidueField.Polynomial
import TauCeti.RingTheory.Valuation.Polynomial.Basic

/-!
# Primitive factorization and generic evaluation for Gauss valuations

Over a valued field `(K, v)` with value group `Γ₀`, a polynomial `q` over `v.valuationSubring` has
nonzero reduction modulo the maximal ideal iff its radius-`1` Gauss valuation is `1`
(`Polynomial.gaussValuation_map_valuationSubring_eq_one_iff`). Every polynomial `p : K[X]` factors
as `C c * q.map _` where `v c = p.gaussValuation v 1`, `q.natDegree = p.natDegree`, and `q` has
nonzero reduction (`Polynomial.exists_eq_C_mul_map_residue_ne_zero`). When `1` plus the sum of the
reduced degrees of primitive factorizations of `(p j).comp (C c * X)` is strictly less than the
cardinality of the residue field (in particular, when `1 + ∑ j ∈ s, (p j).natDegree` is below that
cardinality, or whenever the residue field is infinite), the family `p` simultaneously attains its
Gauss valuations at a single point of prescribed valuation `v c`.

## Main results

* `Polynomial.gaussValuation_map_valuationSubring_eq_one_iff`: a polynomial over
  `v.valuationSubring` has radius-`1` Gauss valuation `1` iff its reduction is nonzero.
* `Polynomial.exists_eq_C_mul_map_residue_ne_zero`: primitive factorization of any polynomial over
  a valued field.
* `Polynomial.exists_forall_valuation_eval_eq_gaussValuation_of_sum_map_residue_natDegree_lt`:
  simultaneous attainment under a cardinality bound on the reduced degrees of primitive
  factorizations.
* `Polynomial.exists_forall_valuation_eval_eq_gaussValuation_of_sum_natDegree_lt`: simultaneous
  attainment under a cardinality bound on the original degrees.
* `Polynomial.exists_forall_valuation_eval_eq_gaussValuation`: the infinite-residue-field corollary.
* `ValuationRing.exists_unit_mem_lifts_of_eval_mem_range`: over a valuation ring with infinite
  residue field, a polynomial over the fraction field is integral as soon as its value at a suitable
  unit, depending on the polynomial, is.
* `Valuation.exists_map_eq_one_and_map_le_map_sum_mul_zpow`: with infinite residue field, a Laurent
  polynomial `∑_{n ∈ F} bₙ uⁿ` has, at a single `u` of valuation `1`, a value of valuation at least
  that of every one of its coefficients.

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, §5.1.
* L. Alpöge, `New.Selmer.gaussVal` in `src/Lib/General/NumberTheory/GaussValuation.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
-/

public section

namespace Polynomial

section GenericEvaluation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- A polynomial with coefficients in `v.valuationSubring` has radius-`1` Gauss valuation at most
`1`. -/
@[simp↓]
theorem gaussValuation_map_valuationSubring_le_one (q : v.valuationSubring[X]) :
    (q.map (algebraMap v.valuationSubring K)).gaussValuation v 1 ≤ 1 :=
  v.gaussValuation_map_integer_subtype_le_one q

/-- A polynomial `q` over `v.valuationSubring` has radius-`1` Gauss valuation `1` iff its
reduction modulo the maximal ideal is nonzero. -/
theorem gaussValuation_map_valuationSubring_eq_one_iff (q : v.valuationSubring[X]) :
    (q.map (algebraMap v.valuationSubring K)).gaussValuation v 1 = 1 ↔
      q.map (IsLocalRing.residue v.valuationSubring) ≠ 0 := by
  have hle := gaussValuation_map_valuationSubring_le_one v q
  constructor
  · intro h1 hzero
    obtain ⟨n, hn, -⟩ := exists_min_eq_gaussValuation v 1 (q.map (algebraMap v.valuationSubring K))
    rw [h1, coeff_map, one_pow, mul_one, ValuationSubring.algebraMap_apply] at hn
    have hu : IsUnit (q.coeff n) :=
      (Valuation.valuationSubring.integers v).isUnit_of_one'
        (by simpa only [ValuationSubring.algebraMap_apply] using hn)
    have hcoeff : (q.map (IsLocalRing.residue v.valuationSubring)).coeff n = 0 := by simp [hzero]
    rw [coeff_map] at hcoeff
    exact (hu.map (IsLocalRing.residue v.valuationSubring)).ne_zero hcoeff
  · intro hne
    obtain ⟨n, hn⟩ : ∃ n, (q.map (IsLocalRing.residue v.valuationSubring)).coeff n ≠ 0 := by
      by_contra! h
      exact hne (by ext n; simpa using h n)
    rw [coeff_map] at hn
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
    refine le_antisymm hle ?_
    have h1 : v ((q.map (algebraMap v.valuationSubring K)).coeff n) = 1 := by
      rw [coeff_map]
      exact (Valuation.valuationSubring.integers v).one_of_isUnit hu
    calc 1 = v ((q.map (algebraMap v.valuationSubring K)).coeff n) * 1 ^ n := by
          rw [h1, one_pow, mul_one]
      _ ≤ (q.map (algebraMap v.valuationSubring K)).gaussValuation v 1 :=
        le_gaussValuation v 1 (q.map (algebraMap v.valuationSubring K)) n

/-- Every polynomial `p` over a valued field `K` factors as `C c * q.map _` where
`v c = p.gaussValuation v 1`, `q.natDegree = p.natDegree`, and `q` has coefficients in
`v.valuationSubring` with nonzero reduction modulo the maximal ideal. -/
theorem exists_eq_C_mul_map_residue_ne_zero (p : K[X]) :
    ∃ (c : K) (q : v.valuationSubring[X]),
      v c = p.gaussValuation v 1 ∧
      p = C c * q.map (algebraMap v.valuationSubring K) ∧
      q.natDegree = p.natDegree ∧
      q.map (IsLocalRing.residue v.valuationSubring) ≠ 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, 1, by simp, by simp, by simp, by simp⟩
  obtain ⟨d, D, hD, hle, -⟩ := v.exists_C_mul_coeff_eq_one hp
  have hd_ne : d ≠ 0 := fun h ↦ by simp [h] at hD
  have hnorm : (C d * p).gaussValuation v 1 = 1 :=
    le_antisymm ((gaussValuation_le_iff v 1).mpr fun n ↦ by simpa using hle n)
      (by simpa [hD] using le_gaussValuation v 1 (C d * p) D)
  obtain ⟨q, hq⟩ : ∃ q : v.valuationSubring[X], q.map (algebraMap v.valuationSubring K) = C d * p :=
    (mem_lifts _).mp (v.gaussValuation_le_one_iff_mem_lifts.mp hnorm.le)
  refine ⟨d⁻¹, q, ?_, ?_, ?_, ?_⟩
  · simp only [gaussValuation_mul, gaussValuation_C] at hnorm
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hnorm]
  · rw [hq, ← mul_assoc, ← C_mul]
    simp [hd_ne]
  · rw [← natDegree_map_eq_of_injective (Valuation.valuationSubring.integers v).hom_inj, hq,
      natDegree_C_mul hd_ne]
  · exact (gaussValuation_map_valuationSubring_eq_one_iff v q).mp (by rwa [hq])

/-- Given primitive factorizations `(p j).comp (C c * X) = C (a j) * (q j).map _` with nonzero
reductions modulo the maximal ideal, if `1 + ∑ j ∈ s, ((q j).map (residue _)).natDegree` is
strictly less than the cardinality of the residue field, then the family `p` simultaneously attains
its Gauss valuations at a point of valuation `v c`. -/
theorem exists_forall_valuation_eval_eq_gaussValuation_of_sum_map_residue_natDegree_lt {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) (c : K) (a : ι → K) (q : ι → v.valuationSubring[X])
    (hfac : ∀ j ∈ s, (p j).comp (C c * X) = C (a j) * (q j).map (algebraMap v.valuationSubring K))
    (hres : ∀ j ∈ s, (q j).map (IsLocalRing.residue v.valuationSubring) ≠ 0)
    (hcard : ((1 + ∑ j ∈ s,
        ((q j).map (IsLocalRing.residue v.valuationSubring)).natDegree : ℕ) : ENat) <
      ENat.card (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ x : K, v x = v c ∧ ∀ j ∈ s, v ((p j).eval x) = (p j).gaussValuation v (v c) := by
  classical
  have hF : ∀ o ∈ s.insertNone,
      (Option.elim' X q o).map (IsLocalRing.residue v.valuationSubring) ≠ 0 :=
    Finset.forall_mem_insertNone.mpr ⟨by simp, fun j hj ↦ hres j hj⟩
  have hdeg_sum : (∑ o ∈ s.insertNone,
      ((Option.elim' X q o).map (IsLocalRing.residue v.valuationSubring)).natDegree) =
      1 + ∑ j ∈ s, ((q j).map (IsLocalRing.residue v.valuationSubring)).natDegree := by
    rw [Finset.sum_insertNone]
    simp
  obtain ⟨u, hu⟩ := exists_forall_isUnit_eval_of_sum_map_residue_natDegree_lt
    s.insertNone (Option.elim' X q) hF (by rwa [hdeg_sum])
  have hu_unit : IsUnit u := by simpa using hu none Finset.none_mem_insertNone
  have hu_val : v (algebraMap v.valuationSubring K u) = 1 :=
    (Valuation.valuationSubring.integers v).one_of_isUnit hu_unit
  refine ⟨c * algebraMap v.valuationSubring K u, by simp only [map_mul, hu_val, mul_one],
    fun j hj ↦ ?_⟩
  have hqu_unit : IsUnit ((q j).eval u) := by
    simpa using hu (some j) (Finset.some_mem_insertNone.mpr hj)
  have hqu_val : v (algebraMap v.valuationSubring K ((q j).eval u)) = 1 :=
    (Valuation.valuationSubring.integers v).one_of_isUnit hqu_unit
  have ha : v (a j) = ((p j).comp (C c * X)).gaussValuation v 1 := by
    rw [hfac j hj, gaussValuation_mul, gaussValuation_C,
      (gaussValuation_map_valuationSubring_eq_one_iff v (q j)).mpr (hres j hj), mul_one]
  have heval : (p j).eval (c * algebraMap v.valuationSubring K u) =
      a j * algebraMap v.valuationSubring K ((q j).eval u) := by
    have h1 : (p j).eval (c * algebraMap v.valuationSubring K u) =
        ((p j).comp (C c * X)).eval (algebraMap v.valuationSubring K u) := by simp [eval_comp]
    rw [h1, hfac j hj]
    simp only [eval_C_mul, eval_map_apply]
  simp only [heval, map_mul, hqu_val, mul_one, ha, gaussValuation_comp_C_mul_X]

/-- Over a valued field whose residue field has cardinality strictly greater than
`1 + ∑ j ∈ s, (p j).natDegree`, finitely many polynomials simultaneously attain their Gauss
valuations at a point of prescribed valuation `v c`. -/
theorem exists_forall_valuation_eval_eq_gaussValuation_of_sum_natDegree_lt {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) (c : K)
    (hcard : ((1 + ∑ j ∈ s, (p j).natDegree : ℕ) : ENat) <
      ENat.card (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ x : K, v x = v c ∧ ∀ j ∈ s, v ((p j).eval x) = (p j).gaussValuation v (v c) := by
  choose a q _ hfac hdeg hres using fun j : ι ↦
    exists_eq_C_mul_map_residue_ne_zero v ((p j).comp (C c * X))
  have hle : 1 + ∑ j ∈ s, ((q j).map (IsLocalRing.residue v.valuationSubring)).natDegree ≤
      1 + ∑ j ∈ s, (p j).natDegree :=
    Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦
      natDegree_map_le.trans ((hdeg j).le.trans (natDegree_comp_C_mul_X_le c (p j)))) 1
  exact exists_forall_valuation_eval_eq_gaussValuation_of_sum_map_residue_natDegree_lt v s p c a q
    (fun j _ ↦ hfac j) (fun j _ ↦ hres j) ((Nat.cast_le.mpr hle).trans_lt hcard)

/-- Over a valued field with infinite residue field, finitely many polynomials simultaneously
attain their Gauss valuations at a point of prescribed valuation `v c`. -/
theorem exists_forall_valuation_eval_eq_gaussValuation
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) (c : K) :
    ∃ x : K, v x = v c ∧ ∀ j ∈ s, v ((p j).eval x) = (p j).gaussValuation v (v c) :=
  exists_forall_valuation_eval_eq_gaussValuation_of_sum_natDegree_lt v s p c
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _)

end GenericEvaluation

end Polynomial

namespace ValuationRing

open IsLocalRing Polynomial

/-- **Testing integrality of a polynomial at a unit.** Let `V` be a valuation ring with infinite
residue field and fraction field `L`. For every `p ∈ L[X]` there is a unit `s` of `V` such that `p`
has coefficients in `V` as soon as `p(s) ∈ V`. -/
theorem exists_unit_mem_lifts_of_eval_mem_range {V L : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field L] [Algebra V L] [IsFractionRing V L] [Infinite (ResidueField V)]
    (p : L[X]) :
    ∃ s : Vˣ, p.eval (algebraMap V L s) ∈ Set.range (algebraMap V L) →
      p ∈ lifts (algebraMap V L) := by
  let v := valuation V L
  have hv : v.Integers V := integers V L
  -- The rings `v.valuationSubring` and `v.integer` have by definition the same elements.
  let e : V ≃+* v.valuationSubring := equivInteger V L
  have : Infinite (ResidueField v.valuationSubring) :=
    .of_injective _ (ResidueField.mapEquiv e).injective
  obtain ⟨x, hx, hp⟩ := exists_forall_valuation_eval_eq_gaussValuation v {()} (fun _ ↦ p) 1
  rw [map_one] at hx hp
  obtain ⟨s, rfl⟩ := hv.exists_of_le_one hx.le
  obtain ⟨s, rfl⟩ := hv.isUnit_iff_valuation_eq_one.mpr hx
  refine ⟨s, fun ⟨y, hy⟩ ↦ (lifts_iff_coeff_lifts p).mpr fun n ↦ hv.exists_of_le_one ?_⟩
  have hle : p.gaussValuation v 1 ≤ 1 := by
    rw [← hp () (Finset.mem_singleton_self _), ← hy]
    exact hv.map_le_one y
  simpa using (gaussValuation_le_iff v 1).mp hle n

end ValuationRing

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

open Polynomial in
/-- Over a valued field with infinite residue field, a Laurent polynomial `∑_{n ∈ F} bₙ uⁿ` has, at
a single `u` of valuation `1`, a value of valuation at least that of every one of its
coefficients. -/
theorem exists_map_eq_one_and_map_le_map_sum_mul_zpow
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] (F : Finset ℤ) (b : ℤ → K) :
    ∃ u : K, v u = 1 ∧ ∀ j ∈ F, v (b j) ≤ v (∑ n ∈ F, b n * u ^ n) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨1, map_one v, by simp⟩
  set N := F.min' hF
  -- the polynomial `P = ∑ bₙ X^(n - N)` attains its Gauss valuation at some `u` of valuation one
  let P : K[X] := ∑ n ∈ F, C (b n) * X ^ (n - N).toNat
  have hPj (j : ℤ) (hj : j ∈ F) : P.coeff (j - N).toNat = b j := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    refine (Finset.sum_eq_single j (fun n hn hnj ↦ ?_) fun h ↦ (h hj).elim).trans (by simp)
    have := F.min'_le n hn
    have := F.min'_le j hj
    exact ite_eq_right_iff.2 fun h ↦ absurd (by omega) hnj
  obtain ⟨u, hu, hP⟩ := exists_forall_valuation_eval_eq_gaussValuation v {()} (fun _ ↦ P) 1
  rw [map_one] at hu
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  -- `∑ bₙ uⁿ = uᴺ P(u)`
  have hsum : ∑ n ∈ F, b n * u ^ n = u ^ N * P.eval u := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (F.min'_le n hn)), mul_left_comm,
      ← zpow_add₀ hu0, add_sub_cancel]
  refine ⟨u, hu, fun j hj ↦ ?_⟩
  rw [hsum, map_mul, map_zpow₀, hu, one_zpow, one_mul, hP () (Finset.mem_singleton_self _), map_one]
  simpa [hPj j hj] using le_gaussValuation v 1 P (j - N).toNat

end Valuation
