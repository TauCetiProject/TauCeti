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

/-- The series `(1 − X^m)^(-d)`, obtained from `(1 − X)^(-d)` by substituting `X ↦ X^m`,
for multiplicity `d` and positive weight `m`. -/
def coloredEulerFactor (R : Type*) [CommRing R] (d m : ℕ) (hm : m ≠ 0) : PowerSeries R :=
  PowerSeries.expand m hm (PowerSeries.invOneSubPow R d).val

/-- The coefficient of a colored Euler factor is a multichoose coefficient at multiples
of its positive weight, and zero at every other degree. -/
theorem coeff_coloredEulerFactor (R : Type*) [CommRing R] (d m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (coloredEulerFactor R d m hm) =
      if m ∣ n then (Nat.multichoose d (n / m) : R) else 0 := by
  rw [coloredEulerFactor, PowerSeries.coeff_expand,
    ← PowerSeries.mk_multichoose_eq_invOneSubPow R d]
  simp only [PowerSeries.coeff_mk]

/-- The positive-weight multichoose series is the corresponding colored Euler factor. -/
theorem one_add_tsum_eq_coloredEulerFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R]
    (d m : ℕ) (hm : m ≠ 0) :
    1 + ∑' j, (Nat.multichoose d (j + 1) : R) •
        (PowerSeries.X : PowerSeries R) ^ (m * (j + 1)) =
      coloredEulerFactor R d m hm := by
  have hs : Summable (fun j => (Nat.multichoose d (j + 1) : R) •
      (PowerSeries.X : PowerSeries R) ^ (m * (j + 1))) :=
    Nat.Partition.summable_genFun_term'
      (fun _ l => (Nat.multichoose d l : R)) hm
  ext n
  rw [map_add,
    hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R n),
    coeff_coloredEulerFactor]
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

/-- Mapping the native colored-partition series to `ℤ` gives the corresponding integer-valued
partition generating function. -/
theorem map_coloredEulerSeries (b : ℕ → ℕ) :
    (coloredEulerSeries b).map (Nat.castRingHom ℤ) =
      Nat.Partition.genFun fun m l => (Nat.multichoose (b m) l : ℤ) := by
  ext n
  simp [coeff_coloredEulerSeries]

/-- The integer image of the colored-partition series is the product of its Euler factors. -/
theorem hasProd_map_coloredEulerSeries (b : ℕ → ℕ) :
    HasProd
      (fun i => coloredEulerFactor ℤ (b (i + 1)) (i + 1) (Nat.succ_ne_zero i))
      ((coloredEulerSeries b).map (Nat.castRingHom ℤ)) := by
  rw [map_coloredEulerSeries]
  convert (Nat.Partition.hasProd_genFun
    fun m l => (Nat.multichoose (b m) l : ℤ)) using 1
  funext i
  exact (one_add_tsum_eq_coloredEulerFactor ℤ
    (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)).symm

/-- A colored Euler factor over a commutative ring has natural coefficients. -/
theorem hasNaturalCoefficients_coloredEulerFactor (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) :
    HasNaturalCoefficients (coloredEulerFactor R d m hm) := by
  apply (PowerSeries.hasNaturalCoefficients_iff_coeff _).2
  intro n
  rw [coeff_coloredEulerFactor]
  split_ifs
  · exact ⟨Nat.multichoose d (n / m), rfl⟩
  · exact ⟨0, by simp⟩

/-- A colored Euler factor is inverse to its finite denominator factor. -/
@[simp]
theorem coloredEulerFactor_mul_one_sub_X_pow_pow (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) :
    coloredEulerFactor R d m hm * (1 - (PowerSeries.X : PowerSeries R) ^ m) ^ d = 1 := by
  simpa [coloredEulerFactor, zpow_natCast,
    PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one] using
    (PowerSeries.expand_invOneSubPow_zpow_natCast_mul_one_sub_X_pow_pow
      (R := R) m hm d)

/-- The finite denominator over a commutative ring at positive weights `1` through `N`. -/
def finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) : PowerSeries R :=
  ∏ m ∈ Finset.range N,
    (1 - (PowerSeries.X : PowerSeries R) ^ (m + 1)) ^ (b (m + 1))

/-- The explicit natural-coefficient inverse of a finite Euler denominator. -/
def finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) : PowerSeries R :=
  ∏ m ∈ Finset.range N,
    coloredEulerFactor R (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

/-- The finite Euler denominator is the product over its positive weights. -/
theorem finiteEulerDenominator_def (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerDenominator R b N =
      ∏ m ∈ Finset.range N, (1 - (X : PowerSeries R) ^ (m + 1)) ^ b (m + 1) := by
  rfl

/-- The finite Euler inverse is the product of its colored Euler factors. -/
theorem finiteEulerInverse_def (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N =
      ∏ m ∈ Finset.range N,
        coloredEulerFactor R (b (m + 1)) (m + 1) (Nat.succ_ne_zero m) := by
  rfl

/-- The empty finite Euler denominator is one. -/
@[simp]
theorem finiteEulerDenominator_zero (R : Type*) [CommRing R] (b : ℕ → ℕ) :
    finiteEulerDenominator R b 0 = 1 := by
  simp [finiteEulerDenominator_def]

/-- The empty finite Euler inverse is one. -/
@[simp]
theorem finiteEulerInverse_zero (R : Type*) [CommRing R] (b : ℕ → ℕ) :
    finiteEulerInverse R b 0 = 1 := by
  simp [finiteEulerInverse_def]

/-- Adding the next positive weight multiplies the finite denominator by its new factor. -/
@[simp]
theorem finiteEulerDenominator_succ (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerDenominator R b (N + 1) =
      finiteEulerDenominator R b N * (1 - (X : PowerSeries R) ^ (N + 1)) ^ b (N + 1) := by
  simp only [finiteEulerDenominator_def, Finset.prod_range_succ]

/-- Adding the next positive weight multiplies the finite inverse by its new Euler factor. -/
@[simp]
theorem finiteEulerInverse_succ (R : Type*) [CommRing R] (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b (N + 1) = finiteEulerInverse R b N *
      coloredEulerFactor R (b (N + 1)) (N + 1) (Nat.succ_ne_zero N) := by
  simp only [finiteEulerInverse_def, Finset.prod_range_succ]

/-- The inverse of a finite Euler denominator over a commutative ring has natural coefficients. -/
theorem hasNaturalCoefficients_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    HasNaturalCoefficients (finiteEulerInverse R b N) := by
  rw [finiteEulerInverse_def]
  exact PowerSeries.HasNaturalCoefficients.prod fun m _ ↦
    hasNaturalCoefficients_coloredEulerFactor R (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

/-- The explicit finite Euler inverse multiplies its denominator to one. -/
@[simp]
theorem finiteEulerInverse_mul_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N * finiteEulerDenominator R b N = 1 := by
  classical
  simp only [finiteEulerInverse_def, finiteEulerDenominator_def, ← Finset.prod_mul_distrib]
  simp [coloredEulerFactor_mul_one_sub_X_pow_pow R]

/-- Every colored Euler factor has constant coefficient one. -/
@[simp]
theorem constantCoeff_coloredEulerFactor (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) :
    PowerSeries.constantCoeff (coloredEulerFactor R d m hm) = 1 := by
  rw [coloredEulerFactor, PowerSeries.constantCoeff_expand,
    PowerSeries.constantCoeff_invOneSubPow]

/-- Every finite Euler inverse has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerInverse R b N) = 1 := by
  simp [finiteEulerInverse_def]

/-- Every finite Euler denominator has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerDenominator R b N) = 1 := by
  simp [finiteEulerDenominator_def]

private theorem coeff_coloredEulerSeries_eq_finiteEulerInverse
    (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n ((coloredEulerSeries b).map (Nat.castRingHom ℤ)) =
      PowerSeries.coeff n (finiteEulerInverse ℤ b N) := by
  rw [← (hasProd_map_coloredEulerSeries b).tprod_eq]
  let m : ℕ → ℕ+ := fun i => i.succPNat
  let f : ℕ → PowerSeries ℤ := fun i => (PowerSeries.invOneSubPow ℤ (b (i + 1))).val
  have hfinite (d : ℕ) : {i | (m i : ℕ) ≤ d}.Finite :=
    (Set.finite_Iic d).subset fun i hi => by
      have : i + 1 ≤ d := by simpa [m] using hi
      exact (Nat.le_succ i).trans this
  have hconst (i : ℕ) : PowerSeries.constantCoeff (f i) = 1 := by
    exact PowerSeries.constantCoeff_invOneSubPow ℤ (b (i + 1))
  rw [finiteEulerInverse_def]
  -- This change unfolds the local abbreviations and the colored factor definition.
  -- The coercion of `i.succPNat` is definitionally `i + 1`; proof irrelevance identifies
  -- its nonzero proof with `Nat.succ_ne_zero i`, keeping the original expanded factors.
  change PowerSeries.coeff n (∏' i, PowerSeries.expand (m i) (m i).ne_zero (f i)) =
    PowerSeries.coeff n (∏ i ∈ Finset.range N,
      PowerSeries.expand (m i) (m i).ne_zero (f i))
  exact PowerSeries.coeff_tprod_expand (m := m) hfinite hconst
    (s := Finset.range N) (n := n) fun i hi ↦ Finset.mem_range.mpr (by
      have : i + 1 ≤ n := by simpa [m] using hi
      omega)

/-- The image of the native colored-partition series is inverse to every denominator prefix
through all coefficients visible in that prefix. -/
theorem coeff_map_coloredEulerSeries_mul_finiteEulerDenominator
    (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
        ((coloredEulerSeries b).map (Nat.castRingHom ℤ) *
          finiteEulerDenominator ℤ b N) =
      (if n = 0 then (1 : ℤ) else 0) := by
  have hD : IsUnit (finiteEulerDenominator ℤ b N) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hprefix := (PowerSeries.coeff_prefix_mul_eq_iff_of_isUnit n hD).2
    (fun k hk ↦ coeff_coloredEulerSeries_eq_finiteEulerInverse b N k (hk.trans hn))
  rw [hprefix n le_rfl, finiteEulerInverse_mul_finiteEulerDenominator]
  simp [PowerSeries.coeff_one]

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
