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

The native colored-partition series has multichoose coefficients and finite-denominator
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

/-- The colored-partition series is the product of its positive-weight multichoose factors. -/
theorem hasProd_coloredEulerSeries (b : ℕ → ℕ) :
    HasProd
      (fun i => 1 + ∑' j,
        Nat.multichoose (b (i + 1)) (j + 1) •
          (X : PowerSeries ℕ) ^ ((i + 1) * (j + 1)))
      (coloredEulerSeries b) :=
  Nat.Partition.hasProd_genFun fun m l => Nat.multichoose (b m) l

/-- The coefficient of a colored Euler factor is a multichoose coefficient at multiples
of its positive weight, and zero at every other degree. -/
theorem coeff_expand_invOneSubPow_natCast (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.expand m hm
        (↑(PowerSeries.invOneSubPow R 1 ^ (d : ℤ)) : PowerSeries R)) =
      if m ∣ n then (Nat.multichoose d (n / m) : R) else 0 := by
  have hu : (↑(PowerSeries.invOneSubPow R 1 ^ (d : ℤ)) : PowerSeries R) =
      ↑(PowerSeries.invOneSubPow R d) := by
    simp only [zpow_natCast, PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one]
  rw [hu, PowerSeries.coeff_expand, ← PowerSeries.mk_multichoose_eq_invOneSubPow R d]
  simp only [PowerSeries.coeff_mk]

/-- The positive-weight multichoose series is the corresponding colored Euler factor. -/
theorem one_add_tsum_eq_expand_invOneSubPow_natCast (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R]
    (d m : ℕ) (hm : m ≠ 0) :
    1 + ∑' j, (Nat.multichoose d (j + 1) : R) •
        (PowerSeries.X : PowerSeries R) ^ (m * (j + 1)) =
      PowerSeries.expand m hm (↑(PowerSeries.invOneSubPow R 1 ^ (d : ℤ)) : PowerSeries R) := by
  have hs : Summable (fun j => (Nat.multichoose d (j + 1) : R) •
      (PowerSeries.X : PowerSeries R) ^ (m * (j + 1))) :=
    Nat.Partition.summable_genFun_term'
      (fun _ l => (Nat.multichoose d l : R)) hm
  ext n
  rw [map_add,
    hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R n),
    coeff_expand_invOneSubPow_natCast]
  split_ifs with hmn
  · rcases hmn with ⟨k, rfl⟩
    cases k with
    | zero =>
        simp [hm]
    | succ k =>
        rw [tsum_eq_single k]
        · simp [hm]
        · intro j hj
          have hne : m * (k + 1) ≠ m * (j + 1) := by
            intro h
            apply hj
            have hkj := Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h.symm
            omega
          simp [hne]
  · have hn : n ≠ 0 := by
      intro h
      apply hmn
      exact h ▸ dvd_zero m
    have hne (j : ℕ) : n ≠ m * (j + 1) := by
      intro h
      apply hmn
      exact ⟨j + 1, h⟩
    simp [hn, hne]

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
    exact (one_add_tsum_eq_expand_invOneSubPow_natCast R
      (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)).symm
  apply (Equiv.pnatEquivNat.symm.hasProd_iff).mp
  simpa only [Function.comp_def, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe] using h

/-- A colored Euler factor over a commutative ring has natural coefficients. -/
theorem hasNaturalCoefficients_expand_invOneSubPow_natCast (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) :
    HasNaturalCoefficients (PowerSeries.expand m hm
      (↑(PowerSeries.invOneSubPow R 1 ^ (d : ℤ)) : PowerSeries R)) := by
  apply (PowerSeries.hasNaturalCoefficients_iff_coeff _).2
  intro n
  rw [coeff_expand_invOneSubPow_natCast]
  split_ifs
  · exact ⟨Nat.multichoose d (n / m), rfl⟩
  · exact ⟨0, by simp⟩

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
    hasNaturalCoefficients_expand_invOneSubPow_natCast R (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

/-- The explicit finite Euler inverse multiplies its denominator to one. -/
@[simp]
theorem finiteEulerInverse_mul_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N * finiteEulerDenominator R b N = 1 := by
  classical
  simp only [finiteEulerInverse, finiteEulerDenominator, ← Finset.prod_mul_distrib]
  simp only [PowerSeries.expand_invOneSubPow_zpow_natCast_mul_one_sub_X_pow_pow,
    Finset.prod_const_one]

/-- Every finite Euler inverse has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerInverse R b N) = 1 := by
  simp only [finiteEulerInverse, map_prod, PowerSeries.constantCoeff_expand,
    zpow_natCast, Units.val_pow_eq_pow_val, map_pow, PowerSeries.constantCoeff_invOneSubPow,
    one_pow, Finset.prod_const_one]

/-- Every finite Euler denominator has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerDenominator R b N) = 1 := by
  simp [finiteEulerDenominator]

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
    have hdiv := (PowerSeries.hasProd_expand_invOneSubPow_zpow_iff
      (e := fun m ↦ (b m : ℤ)).1
      (hasProd_map_coloredEulerSeries (R := ℤ) b)) N
    have hcoeff (k : ℕ) (hk : k ≤ n) :
        PowerSeries.coeff k ((coloredEulerSeries b).map (Nat.castRingHom ℤ)) =
          PowerSeries.coeff k (finiteEulerInverse ℤ b N) := by
      have hc := (PowerSeries.X_pow_dvd_iff.1 hdiv) k (by omega)
      simpa only [map_sub, sub_eq_zero, finiteEulerInverse] using hc
    have hD : IsUnit (finiteEulerDenominator ℤ b N) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hprefix := (PowerSeries.coeff_prefix_mul_eq_iff_of_isUnit n hD).2 hcoeff
    rw [hprefix n le_rfl, finiteEulerInverse_mul_finiteEulerDenominator]
    simp [PowerSeries.coeff_one]
  have hmap : (((coloredEulerSeries b).map (Nat.castRingHom ℤ)) *
      finiteEulerDenominator ℤ b N).map (Int.castRingHom R) =
      (coloredEulerSeries b).map (Nat.castRingHom R) * finiteEulerDenominator R b N := by
    rw [map_mul]
    congr 1
    · ext j
      simp
    · simp [finiteEulerDenominator]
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
    have hD : IsUnit (finiteEulerDenominator R b n) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have heq : PowerSeries.coeff n C = PowerSeries.coeff n (finiteEulerInverse R b n) :=
      (PowerSeries.coeff_prefix_mul_eq_iff_of_isUnit n hD).1 (fun k hk ↦ by
        rw [hC n k hk, finiteEulerInverse_mul_finiteEulerDenominator]
        simp [PowerSeries.coeff_one]) n le_rfl
    rw [heq]
    exact (hasNaturalCoefficients_finiteEulerInverse R b n).coeff n

end

end TauCeti

namespace TauCeti

noncomputable section

/-- The native colored-partition series has constant coefficient one. -/
@[simp]
theorem constantCoeff_coloredEulerSeries (b : ℕ → ℕ) :
    PowerSeries.constantCoeff (coloredEulerSeries b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [coeff_coloredEulerSeries]

/-- The image of the native colored-partition series under any ring homomorphism
from `ℕ` has constant coefficient one. -/
theorem constantCoeff_map_coloredEulerSeries {R : Type*} [CommSemiring R]
    (f : ℕ →+* R) (b : ℕ → ℕ) :
    PowerSeries.constantCoeff ((coloredEulerSeries b).map f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_coloredEulerSeries, map_one]

end

end TauCeti
