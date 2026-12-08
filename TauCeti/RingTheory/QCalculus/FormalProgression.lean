/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Jet
public import TauCeti.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# Formal Euler products over sets of residue classes

For a finite set of starting exponents `s` and a positive stride `d`, take the product of
`1 - X^(r + d*i)` over `r ∈ s` and `i ≥ 0`. Its coefficients stabilize in finite products.
The product over a disjoint union factors into the two corresponding products. With starts
`1, …, d` the progressions exhaust the positive exponents and recover Euler's product.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The coefficientwise product of `1 - X^(r + d*i)` over `r ∈ s` and `i ≥ 0`.
For `s ⊆ Icc 1 d`, this selects the corresponding residue classes among positive exponents,
with the class of zero represented by the start `d`. -/
noncomputable def formalQPochhammerResidueProduct (s : Finset ℕ) (d : ℕ+) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ i ∈ range (n + 1), ∏ r ∈ s, (1 - X ^ (r + (d : ℕ) * i)))

variable {R}

/-- The residue product over no starting exponents is one. -/
@[simp]
theorem formalQPochhammerResidueProduct_empty (d : ℕ+) :
    formalQPochhammerResidueProduct R ∅ d = 1 := by
  ext n
  simp only [formalQPochhammerResidueProduct, coeff_mk, prod_empty, prod_const_one]

private theorem X_pow_dvd_prod_residue_sub_one (s : Finset ℕ) {d i D : ℕ} (hi : D ≤ d * i) :
    X ^ D ∣ (∏ r ∈ s, (1 - (X : R⟦X⟧) ^ (r + d * i))) - 1 := by
  refine X_pow_dvd_prod_sub_one fun r _ ↦ ?_
  rw [sub_sub_cancel_left, dvd_neg]
  exact pow_dvd_pow X (hi.trans (Nat.le_add_left _ _))

/-- At degree `n`, the product is determined by the first `N` factors in every progression
if `n < d * N`. -/
theorem coeff_formalQPochhammerResidueProduct_eq_prod_qPochhammer (s : Finset ℕ) (d : ℕ+)
    {n N : ℕ} (h : n < (d : ℕ) * N) :
    coeff n (formalQPochhammerResidueProduct R s d) =
      coeff n (∏ r ∈ s, qPochhammer (X ^ r) (X ^ (d : ℕ)) N) := by
  rw [formalQPochhammerResidueProduct, coeff_mk]
  simp only [qPochhammer_def, ← pow_mul, ← pow_add]
  rw [prod_comm (s := s)]
  have hcut {M : ℕ} (hM : M ≤ max (n + 1) N) (hnM : n < (d : ℕ) * M) :
      coeff n (∏ i ∈ range (max (n + 1) N), ∏ r ∈ s, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i))) =
        coeff n (∏ i ∈ range M, ∏ r ∈ s, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i))) := by
    refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (range_mono hM) fun i hi ↦ ?_
    have hMi : M ≤ i := Nat.le_of_not_gt fun hlt ↦ (mem_sdiff.mp hi).2 (mem_range.mpr hlt)
    exact X_pow_dvd_prod_residue_sub_one s ((Nat.succ_le_of_lt hnM).trans
      (Nat.mul_le_mul_left _ hMi))
  have hn : n < (d : ℕ) * (n + 1) :=
    (Nat.lt_succ_self n).trans_le (Nat.le_mul_of_pos_left _ d.pos)
  exact (hcut (le_max_left (n + 1) N) hn).symm.trans (hcut (le_max_right (n + 1) N) h)

/-- The finite blocks of Euler factors, one block per step of the progressions, have the
residue product as their infinite product in the coefficientwise topology. -/
theorem hasProd_formalQPochhammerResidueProduct [TopologicalSpace R] (s : Finset ℕ) (d : ℕ+) :
    HasProd (fun i : ℕ ↦ ∏ r ∈ s, (1 - (X : R⟦X⟧) ^ (r + (d : ℕ) * i)))
      (formalQPochhammerResidueProduct R s d) := by
  rw [formalQPochhammerResidueProduct]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ range (n + 1)) fun n i hi ↦ ?_
  have hni : n + 1 ≤ i := Nat.le_of_not_gt fun h ↦ hi (mem_range.mpr h)
  exact X_pow_dvd_prod_residue_sub_one s (hni.trans (Nat.le_mul_of_pos_left i d.pos))

/-- At precision `D`, taking `N` factors of every progression suffices if `D ≤ d * N`. -/
theorem jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer (s : Finset ℕ) (d : ℕ+)
    {D N : ℕ} (h : D ≤ (d : ℕ) * N) :
    jet R D (formalQPochhammerResidueProduct R s d) =
      jet R D (∏ r ∈ s, qPochhammer (X ^ r) (X ^ (d : ℕ)) N) :=
  jet_eq_jet_iff.mpr fun _ hn ↦
    coeff_formalQPochhammerResidueProduct_eq_prod_qPochhammer s d (hn.trans_le h)

/-- Removing the first block of Euler factors shifts every start forward by the stride. -/
theorem formalQPochhammerResidueProduct_eq_prod_mul (s : Finset ℕ) (d : ℕ+) :
    formalQPochhammerResidueProduct R s d =
      (∏ r ∈ s, (1 - X ^ r)) *
        formalQPochhammerResidueProduct R (s.image fun r ↦ r + (d : ℕ)) d := by
  apply eq_of_forall_jet_eq
  intro D
  have hD : D ≤ (d : ℕ) * D := Nat.le_mul_of_pos_left D d.pos
  have hD' : D ≤ (d : ℕ) * (D + 1) :=
    hD.trans (Nat.mul_le_mul_left _ (Nat.le_succ D))
  rw [map_mul, jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer s d hD',
    jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer _ d hD, ← map_mul]
  have hadd : Function.Injective (fun r : ℕ ↦ r + (d : ℕ)) :=
    fun _ _ h ↦ Nat.add_right_cancel h
  simp only [prod_image hadd.injOn, qPochhammer_succ', ← pow_add, prod_mul_distrib]

/-- A zero start makes the first block contain the factor `1 - X^0 = 0`. -/
@[simp]
theorem formalQPochhammerResidueProduct_eq_zero_of_zero_mem (s : Finset ℕ) (d : ℕ+)
    (hs : 0 ∈ s) : formalQPochhammerResidueProduct R s d = 0 := by
  rw [formalQPochhammerResidueProduct_eq_prod_mul, prod_eq_zero hs (by simp), zero_mul]

/-- A residue product with positive starts has constant coefficient one. -/
@[simp]
theorem constantCoeff_formalQPochhammerResidueProduct (s : Finset ℕ) (d : ℕ+) (hs : 0 ∉ s) :
    constantCoeff (formalQPochhammerResidueProduct R s d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_formalQPochhammerResidueProduct_eq_prod_qPochhammer s d (N := 1) (by simp),
    coeff_zero_eq_constantCoeff_apply, map_prod]
  refine prod_eq_one fun r hr ↦ ?_
  have hr₀ : r ≠ 0 := fun h ↦ hs (h ▸ hr)
  simp [qPochhammer_one, zero_pow hr₀]

/-- A residue product with positive starts is a unit. -/
theorem isUnit_formalQPochhammerResidueProduct (s : Finset ℕ) (d : ℕ+) (hs : 0 ∉ s) :
    IsUnit (formalQPochhammerResidueProduct R s d) :=
  isUnit_iff_constantCoeff.mpr (by simp [hs])

/-- Coefficientwise ring homomorphisms preserve residue products. -/
@[simp]
theorem map_formalQPochhammerResidueProduct {S : Type*} [CommRing S] (f : R →+* S)
    (s : Finset ℕ) (d : ℕ+) :
    map f (formalQPochhammerResidueProduct R s d) = formalQPochhammerResidueProduct S s d := by
  ext n
  rw [coeff_map]
  simp only [formalQPochhammerResidueProduct, coeff_mk]
  rw [← coeff_map]
  simp

/-- A disjoint union of starting exponents gives the product of the two residue products. -/
theorem formalQPochhammerResidueProduct_union {s t : Finset ℕ} (hst : Disjoint s t) (d : ℕ+) :
    formalQPochhammerResidueProduct R (s ∪ t) d =
      formalQPochhammerResidueProduct R s d * formalQPochhammerResidueProduct R t d := by
  apply eq_of_forall_jet_eq
  intro D
  have hD : D ≤ (d : ℕ) * D := Nat.le_mul_of_pos_left D d.pos
  rw [map_mul, jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer _ _ hD,
    jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer _ _ hD,
    jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer _ _ hD, prod_union hst, map_mul]

/-- The residue product over `s` is the product of the residue products of its single
progressions. -/
theorem prod_formalQPochhammerResidueProduct_singleton (s : Finset ℕ) (d : ℕ+) :
    ∏ r ∈ s, formalQPochhammerResidueProduct R {r} d = formalQPochhammerResidueProduct R s d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [prod_insert hr, ih, insert_eq,
      formalQPochhammerResidueProduct_union (disjoint_singleton_left.2 hr)]

/-- Taking every residue class of positive exponents recovers the pentagonal series. -/
theorem formalQPochhammerResidueProduct_Icc_eq_pentagonalSeries (d : ℕ+) :
    formalQPochhammerResidueProduct R (Icc 1 (d : ℕ)) d = pentagonalSeries R := by
  apply eq_of_forall_jet_eq
  intro D
  have hD : D ≤ (d : ℕ) * D := Nat.le_mul_of_pos_left D d.pos
  rw [jet_formalQPochhammerResidueProduct_eq_prod_qPochhammer _ _ hD,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [add_comm 1, prod_qPochhammer_progressions, ← formalQPochhammerTail_one]
  refine jet_eq_jet_iff.mpr fun n hn ↦ ?_
  simpa only [map_one, one_mul] using
    (coeff_formalQPochhammerTail_of_le (1 : R) (hn.le.trans hD)).symm

/-- If multiplying a series by Euler's product gives the product over one part of a residue
partition, the series is the inverse of the product over the complementary part. -/
theorem eq_invOfUnit_of_mul_pentagonalSeries_eq (d : ℕ+) {s t : Finset ℕ} {S : R⟦X⟧}
    (hst : Disjoint s t) (hUnion : s ∪ t = Icc 1 (d : ℕ))
    (hS : S * pentagonalSeries R = formalQPochhammerResidueProduct R t d) :
    S = (formalQPochhammerResidueProduct R s d).invOfUnit 1 := by
  have hzero : 0 ∉ s ∪ t := by simp [hUnion]
  have hs : 0 ∉ s := fun h ↦ hzero (mem_union_left _ h)
  have ht : 0 ∉ t := fun h ↦ hzero (mem_union_right _ h)
  have hunit := isUnit_formalQPochhammerResidueProduct (R := R) t d ht
  have heuler := formalQPochhammerResidueProduct_union (R := R) hst d
  rw [hUnion, formalQPochhammerResidueProduct_Icc_eq_pentagonalSeries d] at heuler
  refine eq_invOfUnit_of_mul_mul_eq S hunit.isRegular.right (by simp [hs]) ?_
  rwa [← heuler]

end TauCeti
