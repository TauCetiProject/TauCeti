/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.HahnSeries.PowerSeries
import TauCeti.Data.Int.MulPred
public import TauCeti.RingTheory.Polynomial.GaussianBinomial
import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Formal Jacobi triple product

The finite bilateral form of Cauchy's q-binomial theorem supplies the coefficients of the
formal triple product. Passing to each coefficient uses just finite truncation.

## References

* G. E. Andrews, *A simple proof of Jacobi's triple product identity*.
* Axiom Math, `RogersRamanujan-artifacts`,
  [`jacobi-triple-product/solution.lean`](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean#L1945-L1948)
  (universal formal identity as a statement reference).
-/

public noncomputable section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

private theorem bilateralExponent_eq (r N : ℕ) :
    (r.choose 2 : ℤ) + (N.choose 2 : ℤ) + (1 - (N : ℤ)) * r =
      ((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2 := by
  refine mul_left_cancel₀ (a := (2 : ℤ)) two_ne_zero ?_
  rw [show ((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2 =
    ((r : ℤ) - N + 1) * ((r : ℤ) - N + 1 - 1) / 2 by congr 1; ring]
  rw [Int.two_mul_mul_sub_one_ediv_two]
  rw [Int.natCast_choose_two, Int.natCast_choose_two]
  simp only [mul_add, Int.two_mul_mul_sub_one_ediv_two]
  ring

private theorem prod_one_add_qpow_inv {A : Type*} [CommRing A] (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s⁻¹ * q ^ i) : A))) =
      ↑(s ^ (-(N : ℤ)) * q ^ N.choose 2) *
        ∏ i ∈ range N, (1 + (↑(s * q ^ (-(i : ℤ))) : A)) := by
  have h (i : ℕ) : (s⁻¹ * q ^ i) * (s * q ^ (-(i : ℤ))) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel, ← zpow_natCast q i, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
  calc
    _ = ∏ i ∈ range N, (↑(s⁻¹ * q ^ i) : A) * (1 + (↑(s * q ^ (-(i : ℤ))) : A)) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [mul_add, mul_one, ← Units.val_mul, h i, Units.val_one, add_comm]
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      rw [← Units.coe_prod]
      apply congrArg (fun u : Aˣ ↦ (u : A))
      rw [prod_mul_distrib, prod_const, card_range, Finset.prod_pow_eq_pow_sum,
        sum_range_id, Nat.choose_two_right,
        zpow_neg, zpow_natCast, inv_pow]

private theorem prod_one_add_qpow_join {A : Type*} [CommRing A] (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s * q ^ (i + 1)) : A))) *
        (∏ i ∈ range N, (1 + (↑(s * q ^ (-(i : ℤ))) : A))) =
      ∏ i ∈ range (N + N), (1 + (↑(q ^ i * (s * q ^ (1 - (N : ℤ)))) : A)) := by
  rw [prod_range_add, mul_comm]
  congr 1
  · rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    congr 2
    rw [← zpow_natCast q i]
    have he : -((N - 1 - i : ℕ) : ℤ) = 1 - (N : ℤ) + i := by
      have := mem_range.mp hi
      omega
    rw [he, zpow_add]
    ac_rfl
  · refine prod_congr rfl fun i _ ↦ ?_
    congr 2
    rw [← zpow_natCast q (N + i), ← zpow_natCast q (i + 1)]
    push_cast
    rw [mul_left_comm, ← zpow_add]
    congr 2
    ring

/-- The finite bilateral q-binomial identity with a unit base. The signed charge is `r - N`. -/
theorem prod_one_add_zpow_eq_sum_bilateral_gaussianBinomial {A : Type*} [CommRing A]
    (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s * q ^ (i + 1)) : A))) *
        (∏ i ∈ range N, (1 + (↑(s⁻¹ * q ^ i) : A))) =
      ∑ r ∈ range (N + N + 1),
        (↑(s ^ ((r : ℤ) - N) * q ^ (((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2)) : A) *
          gaussianBinomial (q : A) (N + N) r := by
  rw [prod_one_add_qpow_inv, mul_left_comm, prod_one_add_qpow_join]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  rw [prod_one_add_pow_mul_eq_sum_gaussianBinomial, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hcharge : (s ^ ((r : ℤ) - N) * q ^ (((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2)) =
    (s ^ (-(N : ℤ)) * q ^ N.choose 2) * (q ^ r.choose 2 * (s * q ^ (1 - (N : ℤ))) ^ r) := by
      rw [← bilateralExponent_eq]
      simp only [← zpow_natCast q (N.choose 2), ← zpow_natCast q (r.choose 2),
        ← zpow_natCast (s * q ^ (1 - (N : ℤ))) r]
      rw [mul_zpow, ← zpow_mul]
      have hm : (1 - (N : ℤ)) * r = r * (1 - (N : ℤ)) := mul_comm _ _
      calc
        _ = (s ^ (-(N : ℤ)) * s ^ (r : ℤ)) *
            (q ^ (N.choose 2 : ℤ) * q ^ (r.choose 2 : ℤ) * q ^ ((1 - (N : ℤ)) * r)) := by
              repeat' rw [zpow_add]
              rw [zpow_sub, zpow_neg]
              rw [hm]
              ac_rfl
        _ = _ := by
          rw [hm]
          simp only [mul_comm, mul_left_comm, mul_assoc]
  have hval := congrArg (fun t : Aˣ ↦ (t : A)) hcharge
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hval
  calc
    _ = (↑(s ^ (-(N : ℤ))) * (↑q : A) ^ N.choose 2 *
        ((↑q : A) ^ r.choose 2 * (↑s * ↑(q ^ (1 - (N : ℤ)))) ^ r)) *
        gaussianBinomial (q : A) (N + N) r := by ring
    _ = _ := by rw [← hval]

private def hahnMonomialUnit (A : Type*) [CommRing A] :
    Multiplicative ℤ →* (HahnSeries ℤ A)ˣ where
  toFun i :=
    ⟨HahnSeries.single i.toAdd 1, HahnSeries.single (-i.toAdd) 1,
      by simp [HahnSeries.single_mul_single], by simp [HahnSeries.single_mul_single]⟩
  map_one' := Units.ext (by simp)
  map_mul' i j := Units.ext (by simp [HahnSeries.single_mul_single])

private theorem hahnMonomialUnit_zpow_val (A : Type*) [CommRing A] (k : ℤ) :
    (((hahnMonomialUnit A (Multiplicative.ofAdd 1)) ^ k : (HahnSeries ℤ A)ˣ) : HahnSeries ℤ A) =
      HahnSeries.single k 1 := by
  rw [← map_zpow]
  change HahnSeries.single ((Multiplicative.ofAdd (1 : ℤ) ^ k).toAdd) 1 = _
  rw [Int.toAdd_zpow]
  change HahnSeries.single (1 * k) (1 : A) = _
  rw [one_mul]

private theorem ofPowerSeries_monomial (A : Type*) [CommRing A] (u : Aˣ) (m : ℕ) :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.C (u : A) * PowerSeries.X ^ m) =
      ↑(Units.map (HahnSeries.C : A →+* HahnSeries ℤ A).toMonoidHom u *
        (hahnMonomialUnit A (Multiplicative.ofAdd 1)) ^ (m : ℤ)) := by
  rw [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, Units.val_mul,
    hahnMonomialUnit_zpow_val]
  rfl

private def triangularCharge (d e : ℕ) (k : ℤ) : ℤ :=
  (d : ℤ) * (k * (k + 1) / 2) - (e : ℤ) * k

private theorem triangularCharge_nonneg {d e : ℕ} (he : e ≤ d) (k : ℤ) :
    0 ≤ triangularCharge d e k := by
  have hrs := Int.two_mul_mul_sub_one_ediv_two (k + 1)
  rw [show k + 1 - 1 = k by omega, mul_comm (k + 1) k] at hrs
  have he' : (e : ℤ) ≤ d := by exact_mod_cast he
  unfold triangularCharge
  by_cases hk : 0 ≤ k
  · have hT : k ≤ k * (k + 1) / 2 := by
      have hk₁ : 0 ≤ k * (k - 1) := Int.zero_le_mul_sub_one k
      nlinarith
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right he' hk).trans
      (mul_le_mul_of_nonneg_left hT (by positivity)))
  · have hT : 0 ≤ k * (k + 1) / 2 := by
      have _hk' : k ≤ -1 := by omega
      exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans
      (mul_nonneg (by positivity) hT))

private theorem triangularCharge_abs_le {d e : ℕ} (hd : 0 < d) (he : e ≤ d) (k : ℤ) :
    k.natAbs ≤ (triangularCharge d e k).toNat + 1 := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have he' : (e : ℤ) ≤ d := by exact_mod_cast he
  have hpos := triangularCharge_nonneg he k
  have hrs := Int.two_mul_mul_sub_one_ediv_two (k + 1)
  rw [show k + 1 - 1 = k by omega, mul_comm (k + 1) k] at hrs
  have h : (k.natAbs : ℤ) ≤ triangularCharge d e k + 1 := by
    rw [Int.natCast_natAbs]
    unfold triangularCharge
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]
      by_cases hk0 : k = 0
      · simp [hk0]
      have hk₁ : 1 ≤ k := by omega
      have hT : k + (k - 1) ≤ k * (k + 1) / 2 := by
        have hh := Int.zero_le_mul_sub_one (k - 1)
        rw [show k - 1 - 1 = k - 2 by omega] at hh
        nlinarith
      have hE := mul_le_mul_of_nonneg_right he' hk
      have hD := mul_le_mul_of_nonneg_left hT (show (0 : ℤ) ≤ d by positivity)
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) - 1 by omega) (show 0 ≤ k - 1 by omega)]
    · rw [abs_of_neg hk]
      have hT : -k - 1 ≤ k * (k + 1) / 2 := by
        have hh := Int.zero_le_mul_sub_one (-k - 1)
        nlinarith
      have hk₁ : 0 ≤ -k - 1 := by omega
      have hD := mul_le_mul_of_nonneg_left hT (show (0 : ℤ) ≤ d by positivity)
      have hE := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ e by positivity) hk.le
      nlinarith [mul_le_mul_of_nonneg_right hd' hk₁]
  exact_mod_cast (show (k.natAbs : ℤ) ≤ ((triangularCharge d e k).toNat : ℤ) + 1 by
    simpa [Int.toNat_of_nonneg hpos] using h)

private def upperFactor {R : Type*} [CommRing R] (a : Rˣ) (d e i : ℕ) : R⟦X⟧ :=
  1 + C (a : R) * X ^ (d * (i + 1) - e)

private def lowerFactor {R : Type*} [CommRing R] (a : Rˣ) (d e i : ℕ) : R⟦X⟧ :=
  1 + C (↑(a⁻¹) : R) * X ^ (d * i + e)

private def chargeTerm {R : Type*} [CommRing R] (a : Rˣ) (d e : ℕ) (k : ℤ) : R⟦X⟧ :=
  C (↑(a ^ k) : R) * X ^ (triangularCharge d e k).toNat

private theorem prod_factors_eq_sum_charges {R : Type*} [CommRing R]
    (a : Rˣ) {d e : ℕ} (he : e ≤ d) (N : ℕ) :
    (∏ i ∈ range N, upperFactor a d e i) * (∏ i ∈ range N, lowerFactor a d e i) =
      ∑ r ∈ range (N + N + 1), chargeTerm a d e ((r : ℤ) - N) *
        gaussianBinomial (X ^ d : R⟦X⟧) (N + N) r := by
  let φ := HahnSeries.ofPowerSeries ℤ R
  let v := hahnMonomialUnit R (Multiplicative.ofAdd 1)
  let Cᵤ : Rˣ →* (HahnSeries ℤ R)ˣ := Units.map (HahnSeries.C : R →+* HahnSeries ℤ R).toMonoidHom
  let q := v ^ (d : ℤ)
  let s := Cᵤ a * v ^ (-(e : ℤ))
  have hd (i : ℕ) : e ≤ d * (i + 1) := he.trans (by nlinarith)
  have hu (i : ℕ) : φ (upperFactor a d e i) = 1 + ↑(s * q ^ (i + 1)) := by
    rw [upperFactor, map_add, map_one, ofPowerSeries_monomial]
    congr 2
    dsimp only [q, s]
    rw [mul_assoc, ← zpow_natCast (v ^ (d : ℤ)), ← zpow_mul,
      ← zpow_add, Nat.cast_sub (hd i)]
    congr 2
    push_cast
    ring
  have hl (i : ℕ) : φ (lowerFactor a d e i) = 1 + ↑(s⁻¹ * q ^ i) := by
    rw [lowerFactor, map_add, map_one, ofPowerSeries_monomial]
    congr 2
    dsimp only [q, s]
    rw [mul_inv, ← map_inv, ← zpow_neg, neg_neg, mul_assoc, ← zpow_natCast (v ^ (d : ℤ)),
      ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  have hq : φ (X ^ d : R⟦X⟧) = ↑q := by
    rw [HahnSeries.ofPowerSeries_X_pow]
    exact (hahnMonomialUnit_zpow_val R d).symm
  have hc (k : ℤ) : φ (chargeTerm a d e k) = ↑(s ^ k * q ^ (k * (k + 1) / 2)) := by
    rw [chargeTerm, ofPowerSeries_monomial]
    congr 1
    change Cᵤ (a ^ k) * v ^ ((triangularCharge d e k).toNat : ℤ) = s ^ k * q ^ _
    dsimp only [q, s]
    rw [map_zpow Cᵤ a k, mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_add,
      Int.toNat_of_nonneg (triangularCharge_nonneg he k)]
    congr 2
    unfold triangularCharge
    ring
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
  change φ _ = φ _
  simp only [map_mul, map_prod, map_sum, hu, hl, hc, map_gaussianBinomial, hq]
  exact prod_one_add_zpow_eq_sum_bilateral_gaussianBinomial q s N

private theorem jet_X_pow_eq_zero_of_le {R : Type*} [CommRing R] {D m : ℕ} (hm : D ≤ m) :
    jet R D (X ^ m) = 0 := jet_eq_zero_iff.mpr (pow_dvd_pow X hm)

private theorem jet_qPochhammer_X_pow_eq {R : Type*} [CommRing R] {d D N : ℕ}
    (hd : 0 < d) (hN : D ≤ N) :
    jet R D (qPochhammer (X ^ d) (X ^ d) N) = jet R D (qPochhammer (X ^ d) (X ^ d) D) := by
  simp only [qPochhammer_self, map_prod, map_sub, map_one, ← pow_mul]
  symm
  refine prod_subset (range_mono hN) fun i _ hi ↦ ?_
  rw [jet_X_pow_eq_zero_of_le (by
    have hiD : D ≤ i := by simpa using hi
    nlinarith), sub_zero]

private theorem jet_gaussianBinomial_mul_qPochhammer {R : Type*} [CommRing R]
    {d D m r : ℕ} (hd : 0 < d) (hr : D ≤ r) (hrm : D ≤ m - r) (hrm' : r ≤ m) :
    jet R D (gaussianBinomial (X ^ d) m r) * jet R D (qPochhammer (X ^ d) (X ^ d) D) = 1 := by
  have h := congrArg (jet R D)
    (gaussianBinomial_mul_qPochhammer_mul_qPochhammer (X ^ d : R⟦X⟧) hrm')
  simp only [map_mul] at h
  rw [jet_qPochhammer_X_pow_eq hd hr, jet_qPochhammer_X_pow_eq hd hrm,
    jet_qPochhammer_X_pow_eq hd (hr.trans hrm')] at h
  have hu : IsUnit (qPochhammer (X ^ d) (X ^ d) D : R⟦X⟧) := by
    rw [isUnit_qPochhammer_self_iff]
    intro i _
    rw [← pow_mul]
    exact isUnit_one_sub_X_pow (by positivity)
  obtain ⟨u, hu⟩ := hu.map (jet R D)
  rw [← hu] at h ⊢
  have heq := congrArg (fun t ↦ t * (↑(u⁻¹) : AdjoinRoot (Polynomial.X ^ D : Polynomial R))) h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using heq

private def jacobiFactor {R : Type*} [CommRing R] (a : Rˣ) (d e i : ℕ) : R⟦X⟧ :=
  (1 - (X ^ d) ^ (i + 1)) * upperFactor a d e i * lowerFactor a d e i

private theorem jet_charge_zero {R : Type*} [CommRing R] (a : Rˣ) {d e D : ℕ} {k : ℤ}
    (hk : D ≤ (triangularCharge d e k).toNat) : jet R D (chargeTerm a d e k) = 0 := by
  rw [chargeTerm, map_mul, jet_X_pow_eq_zero_of_le hk, mul_zero]

private theorem jet_prod_jacobi_eq_range_sum {R : Type*} [CommRing R] (a : Rˣ)
    {d e D N : ℕ} (hd : 0 < d) (he : e ≤ d) (hN : 2 * D ≤ N) :
    jet R D (∏ i ∈ range N, jacobiFactor a d e i) =
      ∑ r ∈ range (N + N + 1), jet R D (chargeTerm a d e ((r : ℤ) - N)) := by
  simp only [jacobiFactor, prod_mul_distrib]
  rw [← qPochhammer_self, mul_assoc, prod_factors_eq_sum_charges a he, mul_sum, map_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N + N := by simpa [Nat.lt_succ_iff] using mem_range.mp hr
  let k := (r : ℤ) - N
  by_cases hk : D ≤ (triangularCharge d e k).toNat
  · have hzero := jet_charge_zero a hk
    dsimp only [k] at hzero
    simp only [map_mul, hzero, zero_mul, mul_zero]
  · have hsmall : k.natAbs ≤ D := by
      have := triangularCharge_abs_le hd he k
      omega
    have hleft : D ≤ r := by
      have h : -k ≤ ↑k.natAbs := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -k))
      omega
    have hright : D ≤ N + N - r := by
      have h : k ≤ ↑k.natAbs := Int.le_natAbs
      omega
    simp only [map_mul]
    calc
      _ = jet R D (chargeTerm a d e k) *
          (jet R D (gaussianBinomial (X ^ d) (N + N) r) *
          jet R D (qPochhammer (X ^ d) (X ^ d) N)) := by ring
      _ = _ := by
        rw [jet_qPochhammer_X_pow_eq hd (by omega : D ≤ N),
          jet_gaussianBinomial_mul_qPochhammer hd hleft hright hr', mul_one]

private theorem sum_Icc_charge_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℤ → A) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k =
      ∑ r ∈ range (N + N + 1), f ((r : ℤ) - N) := by
  refine sum_bij' (fun k _ ↦ (k + (N : ℤ)).toNat) (fun r _ ↦ (r : ℤ) - N) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply mem_range.mpr
    omega
  · intro r hr
    have hr' := mem_range.mp hr
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro r _
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    congr 1
    omega

private theorem coeff_prod_jacobi_eq_sum {R : Type*} [CommRing R] (a : Rˣ)
    {d e : ℕ} (hd : 0 < d) (he : e ≤ d) (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n (∏ i ∈ range N, jacobiFactor a d e i) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, coeff n (chargeTerm a d e k) := by
  dsimp only
  have hjet := jet_prod_jacobi_eq_range_sum a hd he (D := n + 1)
    (N := 2 * (n + 1)) le_rfl
  rw [← sum_Icc_charge_eq_sum_range (fun k ↦ jet R (n + 1) (chargeTerm a d e k)),
    ← map_sum] at hjet
  simpa only [map_sum] using (jet_eq_jet_iff.mp hjet) n (Nat.lt_succ_self n)

private theorem X_pow_dvd_jacobiFactor_sub_one {R : Type*} [CommRing R] (a : Rˣ)
    {d e D i : ℕ} (hd : 0 < d) (he : e ≤ d) (hi : D ≤ i) :
    (X : R⟦X⟧) ^ D ∣ jacobiFactor a d e i - 1 := by
  apply jet_eq_zero_iff.mp
  simp only [jacobiFactor, upperFactor, lowerFactor, map_sub, map_mul, map_one, map_add, ← pow_mul]
  have hdi : i ≤ d * i := by simpa using Nat.mul_le_mul_right i hd
  have h₁ : D ≤ d * (i + 1) - e := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h₂ : D ≤ d * i + e := by omega
  have h₃ : D ≤ d * (i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [jet_X_pow_eq_zero_of_le h₁, jet_X_pow_eq_zero_of_le h₂, jet_X_pow_eq_zero_of_le h₃]
  simp

private theorem hasProd_hasSum_jacobi {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : Rˣ) {d e : ℕ} (hd : 0 < d) (he : e ≤ d) :
    ∃ G : R⟦X⟧, HasProd (jacobiFactor a d e) G ∧ HasSum (chargeTerm a d e) G := by
  let N (n : ℕ) := 2 * (n + 1)
  refine ⟨_, PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ range (N n))
    (fun n i hi ↦ X_pow_dvd_jacobiFactor_sub_one a hd he (by simp [N] at hi; omega)), ?_⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [PowerSeries.coeff_mk, coeff_prod_jacobi_eq_sum a hd he n]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hlarge : n + 1 ≤ (triangularCharge d e k).toNat := by
    by_contra! hsmall
    have hbound := triangularCharge_abs_le hd he k
    have hleft : -k ≤ ↑k.natAbs := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -k))
    have hright : k ≤ ↑k.natAbs := Int.le_natAbs
    apply hk
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hz := jet_charge_zero a hlarge (D := n + 1)
  rw [← map_zero (jet R (n + 1)), jet_eq_jet_iff] at hz
  simpa using hz n (Nat.lt_succ_self n)

private theorem triangularCharge_quadratic (k : ℤ) :
    (triangularCharge 2 1 k).toNat = k.natAbs ^ 2 := by
  have h := Int.two_mul_mul_sub_one_ediv_two (k + 1)
  rw [show k + 1 - 1 = k by omega, mul_comm (k + 1) k] at h
  have he : triangularCharge 2 1 k = k ^ 2 := by unfold triangularCharge; push_cast; nlinarith
  rw [he, ← Int.natCast_inj]
  simp [Int.toNat_of_nonneg (sq_nonneg k), sq_abs]

variable {R : Type*} [CommRing R]

private theorem jacobiFactor_quadratic (a : Rˣ) : jacobiFactor a 2 1 = fun n : ℕ ↦
    (1 - X ^ (2 * n + 2)) * (1 + C (a : R) * X ^ (2 * n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ (2 * n + 1)) := by
  funext n
  simp only [jacobiFactor, upperFactor, lowerFactor, ← pow_mul]
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, show 2 * n + 2 - 1 = 2 * n + 1 by omega]

private theorem chargeTerm_quadratic (a : Rˣ) :
    chargeTerm a 2 1 = fun k ↦ C (↑(a ^ k) : R) * X ^ (k.natAbs ^ 2) := by
  funext k
  simp only [chargeTerm, triangularCharge_quadratic]

private theorem jacobiFactor_triangular (a : Rˣ) : jacobiFactor a 1 0 = fun n : ℕ ↦
    (1 - X ^ (n + 1)) * (1 + C (a : R) * X ^ (n + 1)) * (1 + C (↑(a⁻¹) : R) * X ^ n) := by
  funext n
  simp [jacobiFactor, upperFactor, lowerFactor]

private theorem chargeTerm_triangular (a : Rˣ) :
    chargeTerm a 1 0 = fun k ↦ C (↑(a ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat) := by
  funext k
  simp [chargeTerm, triangularCharge]

/-- The coefficient of degree `n` of the quadratic Jacobi product is computed using the first
`2 * (n + 1)` factors and the corresponding symmetric range of charges. -/
theorem coeff_jacobiTripleProduct (a : Rˣ) (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n (∏ i ∈ range N, (1 - X ^ (2 * i + 2)) * (1 + C (a : R) * X ^ (2 * i + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ (2 * i + 1))) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, coeff n (C (↑(a ^ k) : R) * X ^ (k.natAbs ^ 2)) := by
  simpa only [jacobiFactor_quadratic, chargeTerm_quadratic] using
    coeff_prod_jacobi_eq_sum a (d := 2) (e := 1) (by decide) (by decide) n

/-- The coefficient of degree `n` of the triangular Jacobi product is computed using the first
`2 * (n + 1)` factors and the corresponding symmetric range of charges. -/
theorem coeff_jacobiTripleProduct_triangular (a : Rˣ) (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n (∏ i ∈ range N, (1 - X ^ (i + 1)) * (1 + C (a : R) * X ^ (i + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ i)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        coeff n (C (↑(a ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat)) := by
  simpa only [jacobiFactor_triangular, chargeTerm_triangular] using
    coeff_prod_jacobi_eq_sum a (d := 1) (e := 0) (by decide) (by decide) n

variable [TopologicalSpace R]

/-- The quadratic Jacobi product and bilateral series have a common coefficientwise limit. -/
theorem exists_hasProd_hasSum_jacobiTripleProduct (a : Rˣ) :
    ∃ G : R⟦X⟧,
      HasProd (fun n : ℕ ↦ (1 - X ^ (2 * n + 2)) * (1 + C (a : R) * X ^ (2 * n + 1)) *
        (1 + C (↑(a⁻¹) : R) * X ^ (2 * n + 1))) G ∧
      HasSum (fun k : ℤ ↦ C (↑(a ^ k) : R) * X ^ (k.natAbs ^ 2)) G := by
  simpa only [jacobiFactor_quadratic, chargeTerm_quadratic] using
    hasProd_hasSum_jacobi a (d := 2) (e := 1) (by decide) (by decide)

/-- The triangular Jacobi product and bilateral series have a common coefficientwise limit. -/
theorem exists_hasProd_hasSum_jacobiTripleProduct_triangular (a : Rˣ) :
    ∃ G : R⟦X⟧,
      HasProd (fun n : ℕ ↦ (1 - X ^ (n + 1)) * (1 + C (a : R) * X ^ (n + 1)) *
        (1 + C (↑(a⁻¹) : R) * X ^ n)) G ∧
      HasSum (fun k : ℤ ↦ C (↑(a ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat)) G := by
  simpa only [jacobiFactor_triangular, chargeTerm_triangular] using
    hasProd_hasSum_jacobi a (d := 1) (e := 0) (by decide) (by decide)

/-- Jacobi's formal triple product with quadratic exponents. -/
theorem jacobiTripleProduct [T2Space R] (a : Rˣ) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (2 * n + 2)) * (1 + C (a : R) * X ^ (2 * n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ (2 * n + 1)))
      (∑' k : ℤ, C (↑(a ^ k) : R) * X ^ (k.natAbs ^ 2)) := by
  obtain ⟨G, hprod, hsum⟩ := exists_hasProd_hasSum_jacobiTripleProduct a
  exact hsum.tsum_eq.symm ▸ hprod

/-- Jacobi's formal triple product with triangular exponents. -/
theorem jacobiTripleProduct_triangular [T2Space R] (a : Rˣ) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (n + 1)) * (1 + C (a : R) * X ^ (n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ n))
      (∑' k : ℤ, C (↑(a ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat)) := by
  obtain ⟨G, hprod, hsum⟩ := exists_hasProd_hasSum_jacobiTripleProduct_triangular a
  exact hsum.tsum_eq.symm ▸ hprod

end TauCeti
