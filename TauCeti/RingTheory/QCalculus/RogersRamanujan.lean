/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.Polynomial.RogersRamanujan
public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.QCalculus.FormalProduct
import TauCeti.RingTheory.QCalculus.Jet

/-!
# Coefficientwise limits of Schur's identities

The finite Schur identities stabilize in every power-series jet. On the unilateral
side the lower Gaussian index stays fixed. On the bilateral side both indices grow,
so the inverse of the Euler series occurs. The two limits are identities of formal
power series over a commutative ring.

## Main results

* `TauCeti.coeff_rogersRamanujanSeries_eq_sum` and
  `TauCeti.coeff_rogersRamanujanSeriesTwo_eq_sum`: the unilateral coefficient cutoffs.
* `TauCeti.rogersRamanujanSeries_eq_theta_mul_invOfUnit` and
  `TauCeti.rogersRamanujanSeriesTwo_eq_theta_mul_invOfUnit`: the two formal limits.

## References

* S. Ole Warnaar, *Partial-sum analogues of the Rogers–Ramanujan identities*, (1.4).
* Axiom Math, [Gaussian coefficient stabilization in the formal Jacobi
  proof](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean#L429-L507)
  (MIT-licensed fixed-index coefficient proof adapted using native jets).
-/

public section

open Finset PowerSeries

namespace TauCeti

variable (R : Type*)

private def schurCharge (c h : ℤ) : ℕ :=
  (h * (5 * h + c) / 2).toNat

section Ring

variable [Ring R]

private noncomputable def schurThetaTerm (c h : ℤ) : R⟦X⟧ :=
  C (negOnePowCast R h) * X ^ schurCharge c h

private noncomputable def schurThetaSeries (c : ℤ) : R⟦X⟧ :=
  mk fun d ↦ ∑ h ∈ Icc (-(d : ℤ)) d, coeff d (schurThetaTerm R c h)

/-- The first bilateral Schur theta series, with exponent `h(5h+1)/2`. -/
noncomputable def rogersRamanujanTheta : R⟦X⟧ :=
  schurThetaSeries R 1

/-- The second bilateral Schur theta series, with exponent `h(5h+3)/2`. -/
noncomputable def rogersRamanujanThetaTwo : R⟦X⟧ :=
  schurThetaSeries R 3

/-- The coefficient of the first theta series is its signed sum over `[-d,d]`. -/
theorem coeff_rogersRamanujanTheta (d : ℕ) :
    coeff d (rogersRamanujanTheta R) =
      ∑ h ∈ Icc (-(d : ℤ)) d,
        if d = (h * (5 * h + 1) / 2).toNat then negOnePowCast R h else 0 := by
  simp only [rogersRamanujanTheta, schurThetaSeries, coeff_mk, schurThetaTerm, schurCharge,
    coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- The coefficient of the second theta series is its signed sum over `[-d,d]`. -/
theorem coeff_rogersRamanujanThetaTwo (d : ℕ) :
    coeff d (rogersRamanujanThetaTwo R) =
      ∑ h ∈ Icc (-(d : ℤ)) d,
        if d = (h * (5 * h + 3) / 2).toNat then negOnePowCast R h else 0 := by
  simp only [rogersRamanujanThetaTwo, schurThetaSeries, coeff_mk, schurThetaTerm, schurCharge,
    coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

private theorem coeff_schurThetaTerm_eq_zero {c h : ℤ} {d : ℕ} (hh : d ≠ schurCharge c h) :
    coeff d (schurThetaTerm R c h) = 0 := by
  rw [schurThetaTerm, coeff_C_mul, coeff_X_pow, ite_eq_right hh, mul_zero]

end Ring

variable [CommRing R]

private noncomputable def unilateralSchurSeries (l : ℕ) : R⟦X⟧ :=
  mk fun d ↦ ∑ j ∈ range (d + 1), coeff d
    (X ^ (j ^ 2 + l * j) * invOfUnit (qPochhammer X X j) 1 : R⟦X⟧)

/-- The first Rogers–Ramanujan series, with unilateral exponent `j²`. -/
noncomputable def rogersRamanujanSeries : R⟦X⟧ :=
  unilateralSchurSeries R 0

/-- The second Rogers–Ramanujan series, with unilateral exponent `j² + j`. -/
noncomputable def rogersRamanujanSeriesTwo : R⟦X⟧ :=
  unilateralSchurSeries R 1

/-- In degree `d` only unilateral indices at most `d` can contribute. -/
theorem coeff_rogersRamanujanSeries (d : ℕ) :
    coeff d (rogersRamanujanSeries R) =
      ∑ j ∈ range (d + 1), coeff d
        (X ^ (j ^ 2) * invOfUnit (qPochhammer X X j) 1 : R⟦X⟧) := by
  simp [rogersRamanujanSeries, unilateralSchurSeries]

/-- In degree `d` only unilateral indices at most `d` can contribute to the second series. -/
theorem coeff_rogersRamanujanSeriesTwo (d : ℕ) :
    coeff d (rogersRamanujanSeriesTwo R) =
      ∑ j ∈ range (d + 1), coeff d
        (X ^ (j ^ 2 + j) * invOfUnit (qPochhammer X X j) 1 : R⟦X⟧) := by
  simp [rogersRamanujanSeriesTwo, unilateralSchurSeries]

private theorem constantCoeff_qPochhammer_X (k : ℕ) :
    constantCoeff (qPochhammer X X k : R⟦X⟧) = 1 := by
  rw [qPochhammer_self, map_prod]
  exact prod_eq_one fun i _ ↦ by simp

private theorem jet_gaussianBinomial_eq_invOfUnit {D m k : ℕ} (hD : D ≤ m + 1) :
    jet R D (gaussianBinomial X (k + m) k) =
      jet R D (invOfUnit (qPochhammer X X k) 1) := by
  have hG := jet_gaussianBinomial_add_mul_qPochhammer (R := R) (d := 1)
    (k := k) (m := m) (D := D) (by simpa using hD)
  have hP := congrArg (jet R D)
    (mul_invOfUnit (qPochhammer X X k : R⟦X⟧) 1 (constantCoeff_qPochhammer_X R k))
  simp only [pow_one] at hG
  simp only [map_mul, map_one] at hP
  rw [← mul_one (jet R D (gaussianBinomial X (k + m) k)), ← hP,
    ← mul_assoc, hG, one_mul]

private theorem coeff_unilateralSchurSeries_eq_sum {l d n : ℕ}
    (hcut : ∀ j ≤ d, j ^ 2 + l * j ≤ d → d + 2 * j ≤ n + (j ^ 2 + l * j)) :
    coeff d (unilateralSchurSeries R l) =
      coeff d (∑ j ∈ range (n + 1),
        X ^ (j ^ 2 + l * j) * gaussianBinomial X (n - j) j : R⟦X⟧) := by
  have hn := hcut 0 (Nat.zero_le d) (by simp)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hn
  rw [unilateralSchurSeries, coeff_mk, map_sum]
  have htail (j : ℕ) (_hj : j ∈ range (n + 1)) (hjd : j ∉ range (d + 1)) :
      coeff d (X ^ (j ^ 2 + l * j) * gaussianBinomial X (n - j) j : R⟦X⟧) = 0 := by
    have hdj : d < j := by simpa [mem_range] using hjd
    have hjp : d < j ^ 2 + l * j := by nlinarith
    rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hjp)]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hn)) htail]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [coeff_X_pow_mul']
  by_cases h : j ^ 2 + l * j ≤ d
  · have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcut' := hcut j hjd h
    have hn' : n - j = j + (n - 2 * j) := by omega
    rw [ite_eq_left h, ite_eq_left h, hn']
    have hjets := jet_gaussianBinomial_eq_invOfUnit (R := R) (k := j)
      (m := n - 2 * j) (D := d - (j ^ 2 + l * j) + 1) (by omega)
    exact (jet_eq_jet_iff.mp hjets.symm) _ (Nat.lt_succ_self _)
  · rw [ite_eq_right h, ite_eq_right h]

/-- The first unilateral Schur sum stabilizes to the first formal series in degree `d`
once `n ≥ d + 1`. Its constant coefficient is already stable at `n = 0`. -/
theorem coeff_rogersRamanujanSeries_eq_sum {d n : ℕ} (hn : d + min d 1 ≤ n) :
    coeff d (rogersRamanujanSeries R) = coeff d (rogersRamanujanSum X n) := by
  have hcut (j : ℕ) (hj : j ≤ d) : d + 2 * j ≤ n + (j ^ 2 + 0 * j) := by
    by_cases hz : d = 0
    · have hj0 : j = 0 := by omega
      simp [hz, hj0]
    · have hd1 : min d 1 = 1 := min_eq_right (by omega)
      rw [hd1] at hn
      have hquad : 2 * j ≤ j ^ 2 + 1 := by
        cases j <;> nlinarith
      omega
  simpa only [rogersRamanujanSeries, rogersRamanujanSum_def, zero_mul, add_zero] using
    coeff_unilateralSchurSeries_eq_sum (R := R) (l := 0) (fun j hj _ ↦ hcut j hj)

/-- The second unilateral Schur sum stabilizes to the second formal series in degree `d`
once `n ≥ d`. -/
theorem coeff_rogersRamanujanSeriesTwo_eq_sum {d n : ℕ} (hn : d ≤ n) :
    coeff d (rogersRamanujanSeriesTwo R) = coeff d (rogersRamanujanSumTwo X n) := by
  have hcut (j : ℕ) : d + 2 * j ≤ n + (j ^ 2 + 1 * j) := by
    have hquad : j ≤ j ^ 2 := by cases j <;> nlinarith
    omega
  simpa only [rogersRamanujanSeriesTwo, rogersRamanujanSumTwo_def, one_mul] using
    coeff_unilateralSchurSeries_eq_sum (R := R) (l := 1) (fun j _ _ ↦ hcut j)

private theorem natAbs_le_schurCharge {c : ℤ} (hc₁ : -3 ≤ c) (hc₂ : c ≤ 3) (h : ℤ) :
    h.natAbs ≤ schurCharge c h := by
  have hprod : 2 * |h| ≤ h * (5 * h + c) := by
    rcases lt_trichotomy h 0 with hp | rfl | hp
    · rw [abs_of_neg hp]
      calc
        2 * -h ≤ -(5 * h + c) * -h := mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ = _ := by ring
    · simp
    · rw [abs_of_pos hp, mul_comm 2 h]
      exact mul_le_mul_of_nonneg_left (by omega) hp.le
  have hh : (h.natAbs : ℤ) ≤ h * (5 * h + c) / 2 := by rw [Int.natCast_natAbs]; omega
  unfold schurCharge
  omega

private theorem jet_schurThetaSeries_eq_sum {c : ℤ} (hc₁ : -3 ≤ c) (hc₂ : c ≤ 3) (D : ℕ) :
    jet R D (schurThetaSeries R c) =
      ∑ h ∈ Icc (-(D : ℤ)) D, jet R D (schurThetaTerm R c h) := by
  rw [← map_sum, jet_eq_jet_iff]
  intro d hd
  rw [schurThetaSeries, coeff_mk, map_sum]
  have hsubset : Icc (-(d : ℤ)) d ⊆ Icc (-(D : ℤ)) D := by
    intro h hh
    simp only [mem_Icc] at hh ⊢
    omega
  refine sum_subset hsubset fun h _ hh ↦ ?_
  have hlarge : (d : ℤ) < |h| := by
    rw [mem_Icc, ← abs_le] at hh
    exact lt_of_not_ge hh
  have hlarge' : d < h.natAbs := by
    exact_mod_cast (show (d : ℤ) < (h.natAbs : ℤ) by rwa [Int.natCast_natAbs])
  exact coeff_schurThetaTerm_eq_zero R (hlarge'.trans_le (natAbs_le_schurCharge hc₁ hc₂ h)).ne

private theorem jet_pentagonalSeries_eq_self_qPochhammer (D : ℕ) :
    jet R D (pentagonalSeries R) = jet R D (qPochhammer X X D) := by
  apply jet_eq_jet_iff.mpr
  intro d hd
  rw [← formalQPochhammerTail_one]
  simpa only [map_one, one_mul] using coeff_formalQPochhammerTail_of_le (1 : R) hd.le

private theorem support_schurGaussianTerm_subset {c : ℤ} (m n D : ℕ) :
    Function.support (fun h : ℤ ↦
      schurThetaTerm R c h * gaussianBinomialInt X m (((n : ℤ) - 5 * h) / 2)) ⊆
      (Icc (-((m + n + D + 1 : ℕ) : ℤ)) (↑(m + n + D + 1 : ℕ)) : Set ℤ) := by
  intro h hh
  by_contra hmem
  simp only [coe_Icc, Set.mem_Icc, Nat.cast_add, Nat.cast_one, not_and_or] at hmem
  apply hh
  change schurThetaTerm R c h * gaussianBinomialInt X m (((n : ℤ) - 5 * h) / 2) = 0
  rcases hmem with hlo | hhi
  · rw [gaussianBinomialInt_eq_zero_of_lt _ (by omega), mul_zero]
  · rw [gaussianBinomialInt_of_neg _ _ (by omega), mul_zero]

private theorem jet_schurGaussianSum_mul_pentagonal {c : ℤ}
    (hc₁ : -3 ≤ c) (hc₂ : c ≤ 3) {m n D : ℕ} (hn : 7 * D ≤ n)
    (hm : n + 7 * D ≤ 2 * m + 1) :
    jet R D ((∑ᶠ h : ℤ, schurThetaTerm R c h *
      gaussianBinomialInt X m (((n : ℤ) - 5 * h) / 2)) * pentagonalSeries R) =
      jet R D (schurThetaSeries R c) := by
  rw [finsum_eq_sum_of_support_subset _ (support_schurGaussianTerm_subset R m n D),
    map_mul, map_sum, sum_mul, jet_schurThetaSeries_eq_sum R hc₁ hc₂,
    jet_pentagonalSeries_eq_self_qPochhammer R]
  have hsubset : Icc (-(D : ℤ)) D ⊆ Icc (-((m + n + D + 1 : ℕ) : ℤ)) (↑(m + n + D + 1 : ℕ)) := by
    intro h hh
    simp only [mem_Icc, Nat.cast_add, Nat.cast_one] at hh ⊢
    omega
  rw [← sum_subset hsubset]
  · refine sum_congr rfl fun h hh ↦ ?_
    have hb := mem_Icc.mp hh
    let r : ℤ := ((n : ℤ) - 5 * h) / 2
    have hD₁ : (D : ℤ) ≤ r := by dsimp [r]; omega
    have hD₂ : r ≤ (m : ℤ) - D := by dsimp [r]; omega
    have hr : 0 ≤ r := by omega
    have hjet := jet_gaussianBinomial_mul_qPochhammer (R := R) (d := 1)
      (D := D) (m := m) (r := r.toNat) (by decide) (by omega) (by omega) (by omega)
    simp only [pow_one] at hjet
    change jet R D (schurThetaTerm R c h * gaussianBinomialInt X m r) *
      jet R D (qPochhammer X X D) = _
    rw [gaussianBinomialInt_of_nonneg _ _ hr, map_mul, mul_assoc, hjet, mul_one]
  · intro h _ hh
    have hlarge : (D : ℤ) < |h| := by
      rw [mem_Icc, ← abs_le] at hh
      exact lt_of_not_ge hh
    have hlarge' : D ≤ h.natAbs := by
      exact_mod_cast (show (D : ℤ) ≤ (h.natAbs : ℤ) by rw [Int.natCast_natAbs]; exact hlarge.le)
    have hzero := jet_X_pow_eq_zero_of_le (R := R)
      (hlarge'.trans (natAbs_le_schurCharge hc₁ hc₂ h))
    simp only [schurThetaTerm, map_mul, hzero, mul_zero, zero_mul]

private theorem rogersRamanujanSeries_mul_pentagonalSeries :
    rogersRamanujanSeries R * pentagonalSeries R = rogersRamanujanTheta R := by
  refine eq_of_forall_jet_eq fun D ↦ ?_
  let n := 7 * D
  have hs : jet R D (rogersRamanujanSeries R) = jet R D (rogersRamanujanSum X n) := by
    refine jet_eq_jet_iff.mpr fun d hd ↦ coeff_rogersRamanujanSeries_eq_sum R ?_
    omega
  rw [map_mul, hs, ← map_mul, rogersRamanujanSum_eq_schurAlternatingSum]
  simpa only [schurAlternatingSum_def, schurThetaTerm, schurCharge, rogersRamanujanTheta,
      negOnePowCast_eq_intCast, map_intCast] using
    jet_schurGaussianSum_mul_pentagonal (R := R) (c := 1) (m := n) (n := n) (D := D)
      (by decide) (by decide) le_rfl (by dsimp [n]; omega)

private theorem rogersRamanujanSeriesTwo_mul_pentagonalSeries :
    rogersRamanujanSeriesTwo R * pentagonalSeries R = rogersRamanujanThetaTwo R := by
  refine eq_of_forall_jet_eq fun D ↦ ?_
  let n := 7 * D
  have hs : jet R D (rogersRamanujanSeriesTwo R) = jet R D (rogersRamanujanSumTwo X n) := by
    refine jet_eq_jet_iff.mpr fun d hd ↦ coeff_rogersRamanujanSeriesTwo_eq_sum R ?_
    omega
  rw [map_mul, hs, ← map_mul, rogersRamanujanSumTwo_eq_schurAlternatingSumTwo]
  simpa only [schurAlternatingSumTwo_def, schurThetaTerm, schurCharge, rogersRamanujanThetaTwo,
      negOnePowCast_eq_intCast, map_intCast] using
    jet_schurGaussianSum_mul_pentagonal (R := R) (c := 3) (m := n + 1) (n := n) (D := D)
      (by decide) (by decide) le_rfl (by dsimp [n]; omega)

/-- The first Schur limit identifies the unilateral series with the first bilateral
theta series divided by the Euler series, as a formal identity over any commutative ring. -/
theorem rogersRamanujanSeries_eq_theta_mul_invOfUnit :
    rogersRamanujanSeries R =
      rogersRamanujanTheta R * invOfUnit (pentagonalSeries R) 1 := by
  rw [← rogersRamanujanSeries_mul_pentagonalSeries R, mul_assoc,
    mul_invOfUnit _ _ (by simp), mul_one]

/-- The second Schur limit identifies the unilateral series with the second bilateral
theta series divided by the Euler series, as a formal identity over any commutative ring. -/
theorem rogersRamanujanSeriesTwo_eq_theta_mul_invOfUnit :
    rogersRamanujanSeriesTwo R =
      rogersRamanujanThetaTwo R * invOfUnit (pentagonalSeries R) 1 := by
  rw [← rogersRamanujanSeriesTwo_mul_pentagonalSeries R, mul_assoc,
    mul_invOfUnit _ _ (by simp), mul_one]

end TauCeti
