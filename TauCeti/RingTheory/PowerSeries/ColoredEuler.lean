/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse

public import TauCeti.RingTheory.PowerSeries.NaturalCoefficients
public import TauCeti.RingTheory.PowerSeries.EulerTransform
public import TauCeti.RingTheory.PowerSeries.InvOneSubPow
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Colored Euler factors and finite denominators

The native colored-partition series is the product of the Euler factors
`expand m ((1 - X)^(-b m))`, each of which has multichoose coefficients. This file identifies
that product with the canonical EulerTransform product and proves finite-denominator
inverse identities through every inclusive prefix. An inverse identity for every prefix
certifies natural coefficients at all indices. These formal tools connect finite denominator
computations to complete coefficient families; convergence and modularity remain separate.
-/

public section
open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace TauCeti

noncomputable section

/-- The native colored-partition series with `b m` colors at positive weight `m`. -/
def coloredEulerSeries (b : ℕ → ℕ) : PowerSeries ℕ :=
  Nat.Partition.genFun fun m l => Nat.multichoose (b m) l

/-- The coefficient of the native colored-partition series is the finite partition sum. -/
@[simp]
theorem coeff_coloredEulerSeries (b : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (coloredEulerSeries b) =
      ∑ p : n.Partition, p.parts.toFinsupp.prod (fun m l ↦ Nat.multichoose (b m) l) := by
  exact Nat.Partition.coeff_genFun _ _

/-- The native colored-partition series has constant coefficient one. -/
@[simp]
theorem constantCoeff_coloredEulerSeries (b : ℕ → ℕ) :
    PowerSeries.constantCoeff (coloredEulerSeries b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [coeff_coloredEulerSeries]

/-- Mapping the native colored-partition series to a commutative semiring gives the
corresponding partition generating function. -/
theorem map_coloredEulerSeries {R : Type*} [CommSemiring R] (b : ℕ → ℕ) :
    (coloredEulerSeries b).map (Nat.castRingHom R) =
      Nat.Partition.genFun fun m l => (Nat.multichoose (b m) l : R) := by
  ext n
  simp [coeff_coloredEulerSeries]

/-- The native partition image is the canonical EulerTransform product. -/
theorem hasProd_map_coloredEulerSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (b : ℕ → ℕ) :
    HasProd (fun r : ℕ+ ↦ PowerSeries.expand r r.ne_zero
      (↑(PowerSeries.invOneSubPow R 1 ^ (b r : ℤ)) : PowerSeries R))
      ((coloredEulerSeries b).map (Nat.castRingHom R)) := by
  have h : HasProd (fun i : ℕ ↦ PowerSeries.expand (i + 1) i.succ_ne_zero
      (↑(PowerSeries.invOneSubPow R 1 ^ (b (i + 1) : ℤ)) : PowerSeries R))
      ((coloredEulerSeries b).map (Nat.castRingHom R)) := by
    rw [map_coloredEulerSeries]
    convert (Nat.Partition.hasProd_genFun
      fun m l => (Nat.multichoose (b m) l : R)) using 1
    funext i
    exact (one_add_tsum_eq_expand_invOneSubPow_zpow_natCast R
      (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)).symm
  apply (Equiv.pnatEquivNat.symm.hasProd_iff).mp
  simpa only [Function.comp_def, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
    Nat.succ_eq_add_one] using h

/-- The finite denominator over a commutative ring at positive weights `1` through `N`. -/
def finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) : PowerSeries R :=
  ∏ m ∈ Finset.range N,
    (1 - (PowerSeries.X : PowerSeries R) ^ (m + 1)) ^ (b (m + 1))

/-- The explicit natural-coefficient inverse of a finite Euler denominator. -/
def finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) : PowerSeries R :=
  ∏ m ∈ Finset.range N,
    PowerSeries.expand (m + 1) m.succ_ne_zero
      (↑(PowerSeries.invOneSubPow R 1 ^ (b (m + 1) : ℤ)) : PowerSeries R)

/-- The finite Euler denominator is the product over positive weights through `N`. -/
theorem finiteEulerDenominator_def (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerDenominator R b N =
      ∏ m ∈ Finset.range N, (1 - (X : PowerSeries R) ^ (m + 1)) ^ b (m + 1) := by
  rw [finiteEulerDenominator]

/-- The finite Euler inverse is the product of the expanded inverse factors through `N`. -/
theorem finiteEulerInverse_def (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N = ∏ m ∈ Finset.range N,
      PowerSeries.expand (m + 1) m.succ_ne_zero
        (↑(PowerSeries.invOneSubPow R 1 ^ (b (m + 1) : ℤ)) : PowerSeries R) := by
  rw [finiteEulerInverse]

/-- Changing coefficients commutes with the finite Euler denominator. -/
@[simp]
theorem map_finiteEulerDenominator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → ℕ) (N : ℕ) :
    (finiteEulerDenominator R b N).map f = finiteEulerDenominator S b N := by
  simp [finiteEulerDenominator_def]

/-- Changing coefficients commutes with the finite Euler inverse. -/
@[simp]
theorem map_finiteEulerInverse {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → ℕ) (N : ℕ) :
    (finiteEulerInverse R b N).map f = finiteEulerInverse S b N := by
  simp only [finiteEulerInverse_def, map_prod, PowerSeries.map_expand,
    PowerSeries.map_invOneSubPow_zpow]

/-- The empty finite Euler denominator is one. -/
@[simp]
theorem finiteEulerDenominator_zero (R : Type*) [CommRing R] (b : ℕ → ℕ) :
    finiteEulerDenominator R b 0 = 1 := by
  simp [finiteEulerDenominator]

/-- The empty finite Euler inverse is one. -/
@[simp]
theorem finiteEulerInverse_zero (R : Type*) [CommRing R] (b : ℕ → ℕ) :
    finiteEulerInverse R b 0 = 1 := by
  simp only [finiteEulerInverse, Finset.range_zero, Finset.prod_empty]

/-- Adding the next positive weight multiplies the finite denominator by its new factor. -/
@[simp]
theorem finiteEulerDenominator_succ (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerDenominator R b (N + 1) =
      finiteEulerDenominator R b N * (1 - (X : PowerSeries R) ^ (N + 1)) ^ b (N + 1) := by
  simp only [finiteEulerDenominator, Finset.prod_range_succ]

/-- Adding the next positive weight multiplies the finite inverse by its new Euler factor. -/
@[simp]
theorem finiteEulerInverse_succ (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b (N + 1) = finiteEulerInverse R b N *
      PowerSeries.expand (N + 1) N.succ_ne_zero
        (↑(PowerSeries.invOneSubPow R 1 ^ (b (N + 1) : ℤ)) : PowerSeries R) := by
  simp only [finiteEulerInverse, Finset.prod_range_succ]

/-- The inverse of a finite Euler denominator over a commutative ring has natural coefficients. -/
theorem hasNaturalCoefficients_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    HasNaturalCoefficients (finiteEulerInverse R b N) := by
  rw [finiteEulerInverse]
  exact PowerSeries.HasNaturalCoefficients.prod fun m _ ↦
    hasNaturalCoefficients_expand_invOneSubPow_zpow_natCast R
      (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

/-- The explicit finite Euler inverse multiplies its denominator to one. -/
@[simp]
theorem finiteEulerInverse_mul_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N * finiteEulerDenominator R b N = 1 := by
  classical
  simp only [finiteEulerInverse, finiteEulerDenominator, ← Finset.prod_mul_distrib]
  simp only [PowerSeries.expand_invOneSubPow_zpow_natCast_mul_one_sub_X_pow_pow,
    Finset.prod_const_one]

/-- Every finite Euler denominator has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerDenominator R b N) = 1 := by
  simp [finiteEulerDenominator]

/-- Every finite Euler inverse has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerInverse R b N) = 1 := by
  have h := congrArg (PowerSeries.constantCoeff : PowerSeries R →+* R)
    (finiteEulerInverse_mul_finiteEulerDenominator R b N)
  simpa only [map_mul, constantCoeff_finiteEulerDenominator, mul_one, map_one] using h

/-- The finite Euler denominator is a unit over every commutative ring. -/
theorem isUnit_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) : IsUnit (finiteEulerDenominator R b N) := by
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- The image of the native colored-partition series is inverse to every denominator prefix
through all coefficients visible in that prefix. -/
theorem coeff_map_coloredEulerSeries_mul_finiteEulerDenominator
    {R : Type*} [CommRing R] (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
        ((coloredEulerSeries b).map (Nat.castRingHom R) *
          finiteEulerDenominator R b N) =
      (if n = 0 then (1 : R) else 0) := by
  have hZ : PowerSeries.coeff n
      ((coloredEulerSeries b).map (Nat.castRingHom ℤ) *
        finiteEulerDenominator ℤ b N) = (if n = 0 then (1 : ℤ) else 0) := by
    have hdiv : (X : PowerSeries ℤ) ^ (N + 1) ∣
        (coloredEulerSeries b).map (Nat.castRingHom ℤ) - finiteEulerInverse ℤ b N :=
      (PowerSeries.hasProd_expand_invOneSubPow_zpow_iff
      (e := fun m ↦ (b m : ℤ)).1
      (hasProd_map_coloredEulerSeries (R := ℤ) b)) N
    have h := dvd_mul_of_dvd_left hdiv (finiteEulerDenominator ℤ b N)
    rw [sub_mul, finiteEulerInverse_mul_finiteEulerDenominator] at h
    have hc := PowerSeries.X_pow_dvd_iff.1 h n (by omega)
    simpa only [map_sub, PowerSeries.coeff_one, sub_eq_zero] using hc
  have hmap : (((coloredEulerSeries b).map (Nat.castRingHom ℤ)) *
      finiteEulerDenominator ℤ b N).map (Int.castRingHom R) =
      (coloredEulerSeries b).map (Nat.castRingHom R) * finiteEulerDenominator R b N := by
    rw [map_mul]
    congr 1
    · ext j
      simp
    · exact map_finiteEulerDenominator (Int.castRingHom R) b N
  have he := congrArg (Int.castRingHom R) hZ
  rw [← PowerSeries.coeff_map, hmap] at he
  simpa only [apply_ite, map_one, map_zero] using he

/-- A series inverse to every finite Euler denominator through that prefix has constant
coefficient one and natural coefficients in every degree. -/
theorem constantCoeff_eq_one_and_hasNaturalCoefficients_of_coeff_mul_finiteEulerDenominator
    {R : Type*} [CommRing R] (b : ℕ → ℕ) (C : PowerSeries R)
    (hC : ∀ N n : ℕ, n ≤ N →
      PowerSeries.coeff n (C * finiteEulerDenominator R b N) =
        (if n = 0 then (1 : R) else 0)) :
    PowerSeries.constantCoeff C = 1 ∧ PowerSeries.HasNaturalCoefficients C := by
  constructor
  · simpa only [finiteEulerDenominator_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ↓reduceIte] using hC 0 0 le_rfl
  · apply (PowerSeries.hasNaturalCoefficients_iff_coeff C).2
    intro n
    have heq : PowerSeries.coeff n C = PowerSeries.coeff n (finiteEulerInverse R b n) := by
      apply PowerSeries.coeff_eq_of_coeff_mul_eq_of_isUnit n
        (isUnit_finiteEulerDenominator R b n)
      intro k hk
      rw [hC n k hk, finiteEulerInverse_mul_finiteEulerDenominator, PowerSeries.coeff_one]
    rw [heq]
    exact (hasNaturalCoefficients_finiteEulerInverse R b n).coeff n

end

end TauCeti
