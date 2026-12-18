/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.PowerSeries.EulerTransform
public import TauCeti.RingTheory.PowerSeries.InvOneSubPow

/-!
# Natural coefficients of power series

This file develops natural-coefficient criteria for formal power series.  It constructs the
colored-partition generating series over `ℕ`, relates its image in `ℤ⟦X⟧` to finite Euler
denominators, proves a prefix-inverse criterion for arbitrary integer series, and proves that
division by a geometric denominator with natural coefficients and zero constant term preserves
natural coefficients.  All statements are formal; no analytic convergence or modularity is
asserted.
-/

public section

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace PowerSeries

noncomputable section

/-- Every coefficient of a power series is the cast of a natural number. -/
def HasNaturalCoefficients {R : Type*} [CommSemiring R] (F : PowerSeries R) : Prop :=
  F ∈ (PowerSeries.map (Nat.castRingHom R)).rangeS

/-- Membership in `HasNaturalCoefficients` is witnessed by a power series over `ℕ`. -/
theorem hasNaturalCoefficients_iff {R : Type*} [CommSemiring R] (F : PowerSeries R) :
    HasNaturalCoefficients F ↔
      ∃ G : PowerSeries ℕ, G.map (Nat.castRingHom R) = F := by
  exact RingHom.mem_rangeS

/-- The range-subsemiring representation is equivalent to the original full coefficientwise
criterion; all coefficients, rather than a finite prefix, are retained. -/
theorem hasNaturalCoefficients_iff_coeff {R : Type*} [CommSemiring R] (F : PowerSeries R) :
    HasNaturalCoefficients F ↔ ∀ n : ℕ, ∃ m : ℕ, coeff n F = (m : R) := by
  constructor
  · intro hF
    obtain ⟨G, rfl⟩ := (hasNaturalCoefficients_iff F).mp hF
    intro n
    exact ⟨coeff n G, by simp⟩
  · intro hF
    let a : ℕ → ℕ := fun n ↦ Classical.choose (hF n)
    apply (hasNaturalCoefficients_iff F).mpr
    refine ⟨PowerSeries.mk a, ?_⟩
    ext n
    simpa [a] using (Classical.choose_spec (hF n)).symm

/-- Mapping a series over `ℕ` to a commutative semiring gives natural coefficients. -/
theorem hasNaturalCoefficients_map_nat {R : Type*} [CommSemiring R] (F : PowerSeries ℕ) :
    HasNaturalCoefficients (F.map (Nat.castRingHom R)) := by
  exact RingHom.mem_rangeS_self (PowerSeries.map (Nat.castRingHom R)) F

/-- The constant series one has natural coefficients. -/
theorem hasNaturalCoefficients_one {R : Type*} [CommSemiring R] :
    HasNaturalCoefficients (1 : PowerSeries R) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.one_mem

/-- A sum of two series with natural coefficients again has natural coefficients. -/
theorem HasNaturalCoefficients.add {R : Type*} [CommSemiring R] {F G : PowerSeries R}
    (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G) :
    HasNaturalCoefficients (F + G) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.add_mem hF hG

/-- A product of two series with natural coefficients again has natural coefficients. -/
theorem HasNaturalCoefficients.mul {R : Type*} [CommSemiring R] {F G : PowerSeries R}
    (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G) :
    HasNaturalCoefficients (F * G) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.mul_mem hF hG

/-- Natural coefficients are preserved by natural powers. -/
theorem HasNaturalCoefficients.pow {R : Type*} [CommSemiring R] {F : PowerSeries R}
    (hF : HasNaturalCoefficients F) (n : ℕ) : HasNaturalCoefficients (F ^ n) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.pow_mem hF n

/-- A finite product of naturally coefficiented series has natural coefficients. -/
theorem HasNaturalCoefficients.prod {R : Type*} [CommSemiring R] {ι : Type*}
    {s : Finset ι} {F : ι → PowerSeries R} (hF : ∀ i ∈ s, HasNaturalCoefficients (F i)) :
    HasNaturalCoefficients (∏ i ∈ s, F i) := by
  exact (PowerSeries.map (Nat.castRingHom R)).rangeS.prod_mem hF

/-- Each coefficient of an integer series with natural coefficients is a natural-number cast. -/
theorem HasNaturalCoefficients.coeff {F : PowerSeries ℤ} (hF : HasNaturalCoefficients F)
    (n : ℕ) : ∃ m : ℕ, coeff n F = (m : ℤ) := by
  exact (hasNaturalCoefficients_iff_coeff F).mp hF n

end

end PowerSeries

namespace TauCeti.PowerSeries

noncomputable section

/-- The native colored-partition series with `b m` colors at positive weight `m`. -/
def coloredEulerSeries (b : ℕ → ℕ) : PowerSeries ℕ :=
  Nat.Partition.genFun fun m l => Nat.multichoose (b m) l

/-- The colored-partition series is the product of its positive-weight multichoose factors. -/
theorem hasProd_coloredEulerSeries (b : ℕ → ℕ) :
    HasProd
      (fun i => 1 + ∑' j,
        Nat.multichoose (b (i + 1)) (j + 1) •
          (X : PowerSeries ℕ) ^ ((i + 1) * (j + 1)))
      (coloredEulerSeries b) :=
  Nat.Partition.hasProd_genFun fun m l => Nat.multichoose (b m) l

/-- The `d`-colored inverse factor over a commutative ring at positive weight `m`. -/
def coloredEulerFactor (R : Type*) [CommRing R] (d m : ℕ) (hm : m ≠ 0) : PowerSeries R :=
  PowerSeries.expand m hm (PowerSeries.invOneSubPow R d).val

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
  rw [coloredEulerFactor, map_add,
    hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R n),
    PowerSeries.coeff_expand]
  split_ifs with hmn
  · rcases hmn with ⟨k, rfl⟩
    cases k with
    | zero =>
        cases d <;>
          simp [PowerSeries.invOneSubPow_zero,
            PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, hm]
    | succ k =>
        rw [tsum_eq_single k]
        · rw [← PowerSeries.mk_multichoose_eq_invOneSubPow R d]
          simp [hm]
        · intro j hj
          have hne : m * (k + 1) ≠ m * (j + 1) := by
            intro h
            apply hj
            exact Nat.add_right_cancel (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h.symm)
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
  simp [coloredEulerSeries]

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

/-- An integer colored Euler factor has natural coefficients. -/
theorem hasNaturalCoefficients_coloredEulerFactor (d m : ℕ) (hm : m ≠ 0) :
    HasNaturalCoefficients (coloredEulerFactor ℤ d m hm) := by
  apply (PowerSeries.hasNaturalCoefficients_iff_coeff _).2
  intro n
  rw [coloredEulerFactor, PowerSeries.coeff_expand]
  split_ifs with hmn
  · refine ⟨Nat.multichoose d (n / m), ?_⟩
    simpa using congrArg (PowerSeries.coeff (R := ℤ) (n / m))
      (PowerSeries.mk_multichoose_eq_invOneSubPow ℤ d).symm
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

/-- The inverse of an integer finite Euler denominator has natural coefficients. -/
theorem hasNaturalCoefficients_finiteEulerInverse (b : ℕ → ℕ) (N : ℕ) :
    HasNaturalCoefficients (finiteEulerInverse ℤ b N) := by
  exact (PowerSeries.map (Nat.castRingHom ℤ)).rangeS.prod_mem fun m _ ↦
    hasNaturalCoefficients_coloredEulerFactor (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

/-- The explicit finite Euler inverse multiplies its denominator to one. -/
@[simp]
theorem finiteEulerInverse_mul_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse R b N * finiteEulerDenominator R b N = 1 := by
  classical
  simp only [finiteEulerInverse, finiteEulerDenominator, ← Finset.prod_mul_distrib]
  simp [coloredEulerFactor_mul_one_sub_X_pow_pow R]

/-- Every colored Euler factor has constant coefficient one. -/
@[simp]
theorem constantCoeff_coloredEulerFactor (R : Type*) [CommRing R]
    (d m : ℕ) (hm : m ≠ 0) :
    PowerSeries.constantCoeff (coloredEulerFactor R d m hm) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coloredEulerFactor,
    PowerSeries.coeff_expand]
  simp only [dvd_zero, ↓reduceIte]
  simpa using congrArg (PowerSeries.coeff (R := R) 0)
    (PowerSeries.mk_multichoose_eq_invOneSubPow R d).symm

/-- Every finite Euler inverse has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerInverse (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerInverse R b N) = 1 := by
  simp [finiteEulerInverse]

/-- Every finite Euler denominator has constant coefficient one. -/
@[simp]
theorem constantCoeff_finiteEulerDenominator (R : Type*) [CommRing R]
    (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerDenominator R b N) = 1 := by
  simp [finiteEulerDenominator]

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
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [f] using congrArg (PowerSeries.coeff (R := ℤ) 0)
      (PowerSeries.mk_multichoose_eq_invOneSubPow ℤ (b (i + 1))).symm
  simpa [coloredEulerFactor, finiteEulerInverse, m, f] using
    (PowerSeries.coeff_tprod_expand (m := m) hfinite hconst
      (s := Finset.range N) (n := n) fun i hi => Finset.mem_range.mpr (by
        have : i + 1 ≤ n := by simpa [m] using hi
        omega))

/-- The image of the native colored-partition series is inverse to every denominator prefix
through all coefficients visible in that prefix. -/
theorem coeff_map_coloredEulerSeries_mul_finiteEulerDenominator
    (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
        ((coloredEulerSeries b).map (Nat.castRingHom ℤ) *
          finiteEulerDenominator ℤ b N) =
      (if n = 0 then (1 : ℤ) else 0) := by
  calc
    PowerSeries.coeff n
        ((coloredEulerSeries b).map (Nat.castRingHom ℤ) *
          finiteEulerDenominator ℤ b N) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 ((coloredEulerSeries b).map (Nat.castRingHom ℤ)) *
          PowerSeries.coeff p.2 (finiteEulerDenominator ℤ b N) :=
      PowerSeries.coeff_mul _ _ _
    _ = ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (finiteEulerInverse ℤ b N) *
          PowerSeries.coeff p.2 (finiteEulerDenominator ℤ b N) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [coeff_coloredEulerSeries_eq_finiteEulerInverse b N p.1]
      rw [Finset.mem_antidiagonal] at hp
      omega
    _ = PowerSeries.coeff n
        (finiteEulerInverse ℤ b N * finiteEulerDenominator ℤ b N) := by
      rw [PowerSeries.coeff_mul]
    _ = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
      rw [finiteEulerInverse_mul_finiteEulerDenominator]
    _ = (if n = 0 then (1 : ℤ) else 0) := by
      simp [PowerSeries.coeff_one]

end

end TauCeti.PowerSeries

namespace PowerSeries

noncomputable section

open TauCeti.PowerSeries

/-- If an integer series is inverse to every finite colored Euler denominator through every
coefficient visible in that prefix, then all its coefficients are natural and its constant
coefficient is one. -/
theorem natural_coefficients_of_colored_euler_product
    (b : ℕ → ℕ) (C : PowerSeries ℤ)
    (hC : ∀ N n : ℕ, n ≤ N →
      PowerSeries.coeff n (C * finiteEulerDenominator ℤ b N) =
        (if n = 0 then (1 : ℤ) else 0)) :
    PowerSeries.constantCoeff C = 1 ∧
      ∀ n : ℕ, ∃ m : ℕ, PowerSeries.coeff n C = (m : ℤ) := by
  constructor
  · simpa [finiteEulerDenominator] using hC 0 0 le_rfl
  · intro n
    let I := finiteEulerInverse ℤ b n
    let D := finiteEulerDenominator ℤ b n
    obtain ⟨m, hm⟩ := (hasNaturalCoefficients_finiteEulerInverse b n).coeff n
    refine ⟨m, ?_⟩
    rw [← hm]
    have hID : I * D = 1 := finiteEulerInverse_mul_finiteEulerDenominator ℤ b n
    have hzero : ∀ k < n + 1, PowerSeries.coeff k ((C - I) * D) = 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      rw [sub_mul, map_sub, hC n k hkn, hID]
      simp
    have hordProd : (n + 1 : ℕ∞) ≤ PowerSeries.order ((C - I) * D) :=
      PowerSeries.nat_le_order _ _ hzero
    have hDorder : PowerSeries.order D = 0 := by
      apply PowerSeries.order_eq_nat.mpr
      constructor
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        rw [constantCoeff_finiteEulerDenominator]
        exact one_ne_zero
      · omega
    rw [PowerSeries.order_mul, hDorder, add_zero] at hordProd
    have hnlt : (n : ℕ∞) < PowerSeries.order (C - I) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hordProd
    have hnzero := PowerSeries.coeff_of_lt_order n hnlt
    exact sub_eq_zero.mp hnzero

end

end PowerSeries

namespace TauCeti.PowerSeries

noncomputable section

/-- The integer image of the native colored-partition series has constant coefficient one. -/
theorem constantCoeff_map_coloredEulerSeries (b : ℕ → ℕ) :
    PowerSeries.constantCoeff ((coloredEulerSeries b).map (Nat.castRingHom ℤ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  simp [coloredEulerSeries]

end

end TauCeti.PowerSeries

namespace PowerSeries

noncomputable section

/-- A natural numerator over `1-B`, where `B` has zero constant term, has natural coefficients
at every degree. -/
theorem natural_coefficients_of_positive_geometric_denominator
    (A B : PowerSeries ℕ) (hB : PowerSeries.constantCoeff B = 0)
    (C : PowerSeries ℤ)
    (hC : C * (1 - B.map (Nat.castRingHom ℤ)) = A.map (Nat.castRingHom ℤ))
    (n : ℕ) :
    ∃ m : ℕ, PowerSeries.coeff n C = (m : ℤ) := by
  let Bz : PowerSeries ℤ := B.map (Nat.castRingHom ℤ)
  let Gz : PowerSeries ℤ := (PowerSeries.mk (1 : ℕ → ℤ)).subst Bz
  have hBz : PowerSeries.constantCoeff Bz = 0 := by
    simp [Bz, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hB]
  have hsubst : PowerSeries.HasSubst Bz :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hBz
  have hgeom : Gz * (1 - Bz) = 1 := by
    dsimp [Gz]
    rw [← PowerSeries.coe_substAlgHom hsubst]
    have h := congrArg (PowerSeries.substAlgHom hsubst)
      (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
    simpa [PowerSeries.substAlgHom_X] using h
  have hGz : HasNaturalCoefficients Gz := by
    apply (hasNaturalCoefficients_iff_coeff Gz).2
    intro e
    have hf := PowerSeries.coeff_subst_finite' hsubst
      (PowerSeries.mk (1 : ℕ → ℤ)) e
    let s := hf.toFinset
    refine ⟨∑ d ∈ s, PowerSeries.coeff e (B ^ d), ?_⟩
    dsimp [Gz]
    rw [PowerSeries.coeff_subst' hsubst, finsum_eq_sum _ hf]
    push_cast
    exact Finset.sum_congr rfl fun d _ => by
      simp [Bz, ← map_pow]
  have hCeq : C = A.map (Nat.castRingHom ℤ) * Gz := by
    calc
      C = C * 1 := by simp
      _ = C * ((1 - Bz) * Gz) := by
        rw [mul_comm (1 - Bz) Gz, hgeom]
      _ = (C * (1 - Bz)) * Gz := by rw [mul_assoc]
      _ = A.map (Nat.castRingHom ℤ) * Gz := by rw [show C * (1 - Bz) =
        A.map (Nat.castRingHom ℤ) by simpa [Bz] using hC]
  rw [hCeq]
  exact ((PowerSeries.hasNaturalCoefficients_map_nat A).mul hGz).coeff n

end

end PowerSeries
