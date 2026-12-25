/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.RingTheory.Binomial
public import Mathlib.Data.Finsupp.SMul

/-!
# Binomial-weighted finite sums of finitely supported functions

`TauCeti.Ring.sum_range_succ_choose_smul_single_natCast_smul_eq_sum_range` shifts a finite
binomial-weighted sum of single-supported functions by one, including its zero endpoint.
`TauCeti.Ring.sum_range_add_one_mul_choose_add_one_smul_single_add` recombines the
successor-weighted sum with a scalar multiple of the unshifted sum.

Both identities use only a commutative binomial ring and a module with additive monoid
structure. They apply independently of vertex algebras, including to left and right
mode-derivative descent.
-/

public section
noncomputable section

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Shift the finite binomial-weighted derivative sum by one, including its zero endpoint. -/
theorem sum_range_succ_choose_smul_single_natCast_smul_eq_sum_range
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℤ → V) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
      Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) =
      ∑ i ∈ Finset.range N,
        (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
          Finsupp.single (m + k - i - 1) (f (i : ℤ)) := by
  classical
  rw [Finset.sum_range_succ' (fun i ↦ _root_.Ring.choose (m : R) i •
    Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) N]
  simp only [Nat.cast_zero, zero_smul, Finsupp.single_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.smul_single, smul_smul]
  push_cast
  rw [sub_add_eq_sub_sub, add_sub_cancel_right]
  congr 2
  ring

/-- Combine a successor-weighted binomial sum with a scalar multiple of the unshifted sum. -/
theorem sum_range_add_one_mul_choose_add_one_smul_single_add
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℕ → V) (N : ℕ) (hN : f N = 0) :
    (∑ i ∈ Finset.range N, (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
      Finsupp.single (m + k - i - 1) (f i)) +
      (k : R) • (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        Finsupp.single (m + k - i - 1) (f i)) =
      ∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        ((m + k - i : ℤ) : R) • Finsupp.single (m + k - i - 1) (f i) := by
  classical
  rw [Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, add_zero,
    Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, smul_zero, add_zero,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_one_mul_choose_add_one, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  have hchoose := choose_mul_add_one_eq (m - 1 : R) i
  simp only [sub_add_cancel] at hchoose
  calc
    (m : R) * _root_.Ring.choose ((m : R) - 1) i +
        (k : R) * _root_.Ring.choose (m : R) i =
      _root_.Ring.choose (m - 1 : R) i * (m : R) +
        _root_.Ring.choose (m : R) i * (k : R) := by ring
    _ = _root_.Ring.choose (m : R) i * ((m : R) - (i : R)) +
        _root_.Ring.choose (m : R) i * (k : R) := by rw [hchoose]
    _ = _root_.Ring.choose (m : R) i * ((m : R) + (k : R) - (i : R)) := by ring


end TauCeti.Ring
