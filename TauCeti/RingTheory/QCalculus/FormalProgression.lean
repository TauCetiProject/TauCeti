/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# Formal q-Pochhammer products on arithmetic progressions

The coefficients of the product `∏_{i ≥ 0} (1 - X^(r + d*i))` are determined by finite
q-Pochhammer products. Here the step `d` is a positive natural number. Taking the product over
the `d` progressions starting at `1, …, d` recovers the Euler product.

The progression product is a limit in the coefficientwise topology and commutes with
coefficientwise ring homomorphisms. A positive starting exponent makes it a unit.
-/

public section

open Filter Finset PowerSeries PowerSeries.WithPiTopology

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The arithmetic-progression product `∏_{i ≥ 0} (1 - X^(r + d*i))` over a commutative ring.
The cutoff at degree `n` includes the first `n + 1` factors, which also handles `r = 0`. -/
noncomputable def formalQPochhammerProgression (r : ℕ) (d : ℕ+) : R⟦X⟧ :=
  mk fun n ↦ coeff n (qPochhammer (X ^ r) (X ^ (d : ℕ)) (n + 1))

variable {R}

/-- The degree `n` coefficient is already determined by the first `N` factors when the exponent
of the next factor exceeds `n`. -/
theorem coeff_formalQPochhammerProgression_eq_qPochhammer (r : ℕ) (d : ℕ+) {n N : ℕ}
    (h : n < r + (d : ℕ) * N) :
    coeff n (formalQPochhammerProgression R r d) =
      coeff n (qPochhammer (X ^ r) (X ^ (d : ℕ)) N) := by
  rw [formalQPochhammerProgression, coeff_mk]
  simp only [qPochhammer_def, ← pow_mul, ← pow_add]
  have hcut {M L : ℕ} (hML : M ≤ L) (hM : n < r + (d : ℕ) * M) :
      coeff n (∏ i ∈ range L, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i))) =
        coeff n (∏ i ∈ range M, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i))) := by
    have hexp (i : ℕ) (hi : i ∈ range L \ range M) : n < r + (d : ℕ) * i := by
      have hMi : M ≤ i := Nat.le_of_not_gt (fun hm ↦ (mem_sdiff.1 hi).2 (mem_range.2 hm))
      exact hM.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hMi) _)
    simpa only [map_one, one_mul] using
      coeff_prod_one_sub_C_mul_X_pow_eq (1 : R) (fun i ↦ r + (d : ℕ) * i) (range_mono hML) hexp
  have hn : n < r + (d : ℕ) * (n + 1) := by
    have := Nat.le_mul_of_pos_left (n + 1) d.pos
    omega
  exact (hcut (le_max_left (n + 1) N) hn).symm.trans (hcut (le_max_right (n + 1) N) h)

/-- The degree `n` coefficient of the finite progression products stabilizes as the index
set grows. -/
theorem coeff_prod_one_sub_X_pow_progression_eventually_eq (r : ℕ) (d : ℕ+) (n : ℕ) :
    ∀ᶠ s in atTop,
      coeff n (∏ i ∈ s, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i))) =
        coeff n (formalQPochhammerProgression R r d) := by
  filter_upwards [eventually_ge_atTop (range (n + 1))] with s hs
  rw [formalQPochhammerProgression, coeff_mk, qPochhammer_def]
  have hexp (i : ℕ) (hi : i ∈ s \ range (n + 1)) : n < r + (d : ℕ) * i := by
    have hni : n + 1 ≤ i := Nat.le_of_not_gt fun h ↦ (mem_sdiff.mp hi).2 (mem_range.mpr h)
    exact hni.trans (Nat.le_add_left_of_le (Nat.le_mul_of_pos_left i d.pos))
  simpa only [map_one, one_mul, ← pow_mul, ← pow_add] using
    coeff_prod_one_sub_C_mul_X_pow_eq (1 : R) (fun i ↦ r + (d : ℕ) * i) hs hexp

/-- In the coefficientwise topology, the progression product is the infinite product
of the factors `1 - X ^ (r + d*i)` for every topology on the coefficient ring. -/
theorem hasProd_formalQPochhammerProgression [TopologicalSpace R] (r : ℕ) (d : ℕ+) :
    HasProd (fun i ↦ (1 - X ^ (r + (d : ℕ) * i) : R⟦X⟧))
      (formalQPochhammerProgression R r d) := by
  rw [HasProd, tendsto_iff_coeff_tendsto]
  exact fun n ↦ tendsto_nhds_of_eventually_eq
    (coeff_prod_one_sub_X_pow_progression_eventually_eq r d n)

/-- Progressions starting with a positive exponent have constant coefficient one. -/
@[simp]
theorem constantCoeff_formalQPochhammerProgression (r : ℕ) (d : ℕ+) (hr : 0 < r) :
    constantCoeff (formalQPochhammerProgression R r d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_formalQPochhammerProgression_eq_qPochhammer r d (N := 0) (by simpa using hr)]
  simp

/-- A progression product with positive starting exponent is a unit. -/
theorem isUnit_formalQPochhammerProgression (r : ℕ) (d : ℕ+) (hr : 0 < r) :
    IsUnit (formalQPochhammerProgression R r d) :=
  isUnit_iff_constantCoeff.mpr (by simp [hr])

/-- Starting the progression at zero introduces the zero factor `1 - X ^ 0`. -/
@[simp]
theorem formalQPochhammerProgression_zero (d : ℕ+) : formalQPochhammerProgression R 0 d = 0 := by
  apply PowerSeries.ext
  intro n
  simp [formalQPochhammerProgression]

/-- The progression product commutes with coefficientwise ring homomorphisms. -/
@[simp]
theorem map_formalQPochhammerProgression {S : Type*} [CommRing S] (f : R →+* S)
    (r : ℕ) (d : ℕ+) :
    map f (formalQPochhammerProgression R r d) = formalQPochhammerProgression S r d := by
  ext n
  rw [coeff_map, formalQPochhammerProgression, formalQPochhammerProgression, coeff_mk, coeff_mk,
    ← coeff_map, map_qPochhammer]
  simp

/-- At precision `D`, the first `N` progression factors suffice whenever the next factor is
congruent to one modulo `X ^ D`. -/
theorem jet_formalQPochhammerProgression_eq_qPochhammer (r : ℕ) (d : ℕ+) {D N : ℕ}
    (h : D ≤ r + (d : ℕ) * N) :
    jet R D (formalQPochhammerProgression R r d) =
      jet R D (qPochhammer (X ^ r) (X ^ (d : ℕ)) N) :=
  jet_eq_jet_iff.mpr fun _ hn ↦
    coeff_formalQPochhammerProgression_eq_qPochhammer r d (hn.trans_le h)

/-- Splitting the Euler product into the `d` residue classes of positive exponents recovers the
pentagonal series. The multiple-of-`d` class starts at `d`. -/
theorem prod_formalQPochhammerProgression_eq_pentagonalSeries (d : ℕ+) :
    (∏ r ∈ range (d : ℕ), formalQPochhammerProgression R (r + 1) d) =
      pentagonalSeries R := by
  apply eq_of_forall_jet_eq
  intro D
  have hdD : D ≤ (d : ℕ) * D := Nat.le_mul_of_pos_left D d.pos
  rw [map_prod]
  calc
    _ = ∏ r ∈ range (d : ℕ), jet R D
        (qPochhammer (X ^ (r + 1)) (X ^ (d : ℕ)) D) :=
      prod_congr rfl fun r _ ↦
        jet_formalQPochhammerProgression_eq_qPochhammer (R := R) (r + 1) d (by omega)
    _ = jet R D (pentagonalSeries R) := by
      rw [← map_prod, prod_qPochhammer_progressions, ← formalQPochhammerTail_one]
      refine jet_eq_jet_iff.mpr fun n hn ↦ ?_
      simpa only [map_one, one_mul] using
        (coeff_formalQPochhammerTail_of_le (1 : R) (hn.le.trans hdD)).symm

end TauCeti
