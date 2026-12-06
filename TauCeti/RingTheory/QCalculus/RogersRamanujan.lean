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

public import TauCeti.RingTheory.QCalculus.FormalProgression
import TauCeti.RingTheory.QCalculus.JacobiTripleProduct

/-!
# Coefficientwise limits of Schur's identities

The finite Schur identities stabilize in every power-series jet. On the unilateral
side the lower Gaussian index stays fixed. On the bilateral side both indices grow,
so the inverse of the Euler series occurs. The two limits are identities of formal
power series over a commutative ring.

## Main results

* `TauCeti.coeff_rogersRamanujanSeries_eq_coeff_rogersRamanujanSum` and
  `TauCeti.coeff_rogersRamanujanSeriesTwo_eq_coeff_rogersRamanujanSumTwo`: the unilateral
  coefficient cutoffs.
* `TauCeti.rogersRamanujanSeries_mul_pentagonalSeries` and
  `TauCeti.rogersRamanujanSeriesTwo_mul_pentagonalSeries`: the two division-free limits.
* `TauCeti.rogersRamanujanSeries_eq_schurAlternatingSeries_mul_invOfUnit` and
  `TauCeti.rogersRamanujanSeriesTwo_eq_schurAlternatingSeriesTwo_mul_invOfUnit`:
  the two formal limits.
* `TauCeti.schurAlternatingSeries_eq_modFiveProduct` and
  `TauCeti.schurAlternatingSeriesTwo_eq_modFiveProduct`: the bilateral Jacobi products.
* `TauCeti.rogersRamanujanSeries_eq_invOfUnit_modFiveProduct` and
  `TauCeti.rogersRamanujanSeriesTwo_eq_invOfUnit_modFiveProduct`: the two formal product identities.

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
noncomputable def schurAlternatingSeries : R⟦X⟧ :=
  schurThetaSeries R 1

/-- The second bilateral Schur theta series, with exponent `h(5h+3)/2`. -/
noncomputable def schurAlternatingSeriesTwo : R⟦X⟧ :=
  schurThetaSeries R 3

/-- The coefficient of the first theta series is its signed sum over `[-d,d]`. -/
theorem coeff_schurAlternatingSeries (d : ℕ) :
    coeff d (schurAlternatingSeries R) =
      ∑ h ∈ Icc (-(d : ℤ)) d,
        if d = (h * (5 * h + 1) / 2).toNat then negOnePowCast R h else 0 := by
  simp only [schurAlternatingSeries, schurThetaSeries, coeff_mk, schurThetaTerm, schurCharge,
    coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- The coefficient of the second theta series is its signed sum over `[-d,d]`. -/
theorem coeff_schurAlternatingSeriesTwo (d : ℕ) :
    coeff d (schurAlternatingSeriesTwo R) =
      ∑ h ∈ Icc (-(d : ℤ)) d,
        if d = (h * (5 * h + 3) / 2).toNat then negOnePowCast R h else 0 := by
  simp only [schurAlternatingSeriesTwo, schurThetaSeries, coeff_mk, schurThetaTerm, schurCharge,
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
    have hjets := jet_gaussianBinomial_eq_jet_invOfUnit (R := R) (k := j)
      (m := n - 2 * j) (D := d - (j ^ 2 + l * j) + 1) (by omega)
    exact (jet_eq_jet_iff.mp hjets.symm) _ (Nat.lt_succ_self _)
  · rw [ite_eq_right h, ite_eq_right h]

/-- The first unilateral Schur sum stabilizes to the first formal series in degree `d`
once `n ≥ d + 1`. Its constant coefficient is already stable at `n = 0`. -/
theorem coeff_rogersRamanujanSeries_eq_coeff_rogersRamanujanSum {d n : ℕ}
    (hn : d + min d 1 ≤ n) :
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
theorem coeff_rogersRamanujanSeriesTwo_eq_coeff_rogersRamanujanSumTwo {d n : ℕ} (hn : d ≤ n) :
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

private theorem lt_schurCharge_of_notMem_Icc {c h : ℤ} {d : ℕ}
    (hc₁ : -3 ≤ c) (hc₂ : c ≤ 3) (hh : h ∉ Icc (-(d : ℤ)) d) :
    d < schurCharge c h := by
  rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs] at hh
  exact (Int.ofNat_lt.mp (lt_of_not_ge hh)).trans_le (natAbs_le_schurCharge hc₁ hc₂ h)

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
  exact coeff_schurThetaTerm_eq_zero R (lt_schurCharge_of_notMem_Icc hc₁ hc₂ hh).ne

private theorem support_schurGaussianTerm_subset {c : ℤ} (m n D : ℕ) :
    Function.support (fun h : ℤ ↦
      schurThetaTerm R c h * gaussianBinomialInt X m (((n : ℤ) - 5 * h) / 2)) ⊆
      (Icc (-((m + n + D + 1 : ℕ) : ℤ)) (↑(m + n + D + 1 : ℕ)) : Set ℤ) := by
  intro h hh
  by_contra hmem
  simp only [coe_Icc, Set.mem_Icc, Nat.cast_add, Nat.cast_one, not_and_or] at hmem
  simp only [Function.mem_support] at hh
  apply hh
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
    jet_pentagonalSeries_eq_jet_qPochhammer_self]
  have hsubset : Icc (-(D : ℤ)) D ⊆ Icc (-((m + n + D + 1 : ℕ) : ℤ)) (↑(m + n + D + 1 : ℕ)) := by
    intro h hh
    simp only [mem_Icc, Nat.cast_add, Nat.cast_one] at hh ⊢
    omega
  rw [← sum_subset hsubset]
  · refine sum_congr rfl fun h hh ↦ ?_
    have hb := mem_Icc.mp hh
    set r : ℤ := ((n : ℤ) - 5 * h) / 2 with hr_def
    have hD₁ : (D : ℤ) ≤ r := by rw [hr_def]; omega
    have hD₂ : r ≤ (m : ℤ) - D := by rw [hr_def]; omega
    have hr : 0 ≤ r := by omega
    have hjet := jet_gaussianBinomial_mul_qPochhammer (R := R) (d := 1)
      (D := D) (m := m) (r := r.toNat) (by decide) (by omega) (by omega) (by omega)
    simp only [pow_one] at hjet
    rw [gaussianBinomialInt_of_nonneg _ _ hr, map_mul, mul_assoc, hjet, mul_one]
  · intro h _ hh
    have hzero := jet_X_pow_eq_zero_of_le (R := R)
      (lt_schurCharge_of_notMem_Icc hc₁ hc₂ hh).le
    simp only [schurThetaTerm, map_mul, hzero, mul_zero, zero_mul]

/-- Multiplying the first Rogers–Ramanujan series by Euler's pentagonal series gives
the first Schur theta series. -/
theorem rogersRamanujanSeries_mul_pentagonalSeries :
    rogersRamanujanSeries R * pentagonalSeries R = schurAlternatingSeries R := by
  refine eq_of_forall_jet_eq fun D ↦ ?_
  let n := 7 * D
  have hs : jet R D (rogersRamanujanSeries R) = jet R D (rogersRamanujanSum X n) := by
    refine jet_eq_jet_iff.mpr fun d hd ↦
      coeff_rogersRamanujanSeries_eq_coeff_rogersRamanujanSum R ?_
    omega
  rw [map_mul, hs, ← map_mul, rogersRamanujanSum_eq_schurAlternatingSum]
  simpa only [schurAlternatingSum_def, schurThetaTerm, schurCharge, schurAlternatingSeries,
      negOnePowCast_eq_intCast, map_intCast] using
    jet_schurGaussianSum_mul_pentagonal (R := R) (c := 1) (m := n) (n := n) (D := D)
      (by decide) (by decide) le_rfl (by dsimp [n]; omega)

/-- Multiplying the second Rogers–Ramanujan series by Euler's pentagonal series gives
the second Schur theta series. -/
theorem rogersRamanujanSeriesTwo_mul_pentagonalSeries :
    rogersRamanujanSeriesTwo R * pentagonalSeries R = schurAlternatingSeriesTwo R := by
  refine eq_of_forall_jet_eq fun D ↦ ?_
  let n := 7 * D
  have hs : jet R D (rogersRamanujanSeriesTwo R) = jet R D (rogersRamanujanSumTwo X n) := by
    refine jet_eq_jet_iff.mpr fun d hd ↦
      coeff_rogersRamanujanSeriesTwo_eq_coeff_rogersRamanujanSumTwo R ?_
    omega
  rw [map_mul, hs, ← map_mul, rogersRamanujanSumTwo_eq_schurAlternatingSumTwo]
  simpa only [schurAlternatingSumTwo_def, schurThetaTerm, schurCharge, schurAlternatingSeriesTwo,
      negOnePowCast_eq_intCast, map_intCast] using
    jet_schurGaussianSum_mul_pentagonal (R := R) (c := 3) (m := n + 1) (n := n) (D := D)
      (by decide) (by decide) le_rfl (by dsimp [n]; omega)

/-- The first Schur limit identifies the unilateral series with the first bilateral
theta series divided by the Euler series, as a formal identity over any commutative ring. -/
theorem rogersRamanujanSeries_eq_schurAlternatingSeries_mul_invOfUnit :
    rogersRamanujanSeries R =
      schurAlternatingSeries R * invOfUnit (pentagonalSeries R) 1 := by
  rw [← rogersRamanujanSeries_mul_pentagonalSeries R, mul_assoc,
    mul_invOfUnit _ _ (by simp), mul_one]

/-- The second Schur limit identifies the unilateral series with the second bilateral
theta series divided by the Euler series, as a formal identity over any commutative ring. -/
theorem rogersRamanujanSeriesTwo_eq_schurAlternatingSeriesTwo_mul_invOfUnit :
    rogersRamanujanSeriesTwo R =
      schurAlternatingSeriesTwo R * invOfUnit (pentagonalSeries R) 1 := by
  rw [← rogersRamanujanSeriesTwo_mul_pentagonalSeries R, mul_assoc,
    mul_invOfUnit _ _ (by simp), mul_one]

/-! ### The residue products modulo five

We use the arithmetic-progression form of the native Jacobi coefficient identity. The
[Axiom Math Jacobi theorem](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean#L1945-L1948)
is a statement reference for that ingredient. The coefficient specialization and residue-class
cancellation below use the native finite q-Pochhammer products.
-/

private theorem val_negOne_zpow {S : Type*} [Ring S] (k : ℤ) :
    (↑((-1 : Sˣ) ^ k) : S) = negOnePowCast S k := by
  let φ : ℤˣ →* Sˣ := Units.map (Int.castRingHom S).toMonoidHom
  have hφ : φ (-1) = -1 := by ext; simp [φ]
  have hpow : φ (k.negOnePow) = (-1 : Sˣ) ^ k := by rw [Int.negOnePow_def, map_zpow, hφ]
  rw [negOnePowCast_eq_intCast]
  exact (congrArg (fun u : Sˣ ↦ (u : S)) hpow).symm

private theorem modFiveJacobi_charge (e k : ℤ) :
    5 * (k * (k + 1) / 2) - e * k = k * (5 * k + (5 - 2 * e)) / 2 := by
  have heven := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self k)
  have heq : k * (5 * k + (5 - 2 * e)) = 2 * (5 * (k * (k + 1) / 2) - e * k) := by
    nlinarith
  rw [heq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

private theorem coeff_modFiveJacobi_finite {e : ℕ} (he : e ≤ 5) (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n ((qPochhammer (X ^ 5) (X ^ 5) N : R⟦X⟧) *
      qPochhammer (X ^ (5 - e)) (X ^ 5) N * qPochhammer (X ^ e) (X ^ 5) N) =
      ∑ k ∈ Icc (-(N : ℤ)) N,
        if n = schurCharge (5 - 2 * (e : ℤ)) k then negOnePowCast R k else 0 := by
  have h := Units.coeff_jacobiTripleProduct_progression (-1 : Rˣ) (d := 5)
    (by decide) he n
  dsimp only at h ⊢
  have hexp (k : ℤ) : (5 * (k * (k + 1) / 2) - (e : ℤ) * k).toNat =
      schurCharge (5 - 2 * (e : ℤ)) k :=
    congrArg Int.toNat (modFiveJacobi_charge (e : ℤ) k)
  simp only [val_negOne_zpow, Nat.cast_ofNat, hexp, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero] at h
  simp only [qPochhammer_def, ← prod_mul_distrib]
  refine (congrArg (coeff n) (prod_congr rfl fun i _ ↦ ?_)).trans h
  have h₁ : 5 * (i + 1) = 5 + 5 * i := by omega
  have h₂ : 5 * (i + 1) - e = 5 - e + 5 * i := by omega
  have h₃ : 5 * i + e = e + 5 * i := Nat.add_comm _ _
  rw [h₂, h₁, h₃]
  simp only [← pow_mul, ← pow_add, ← neg_inv, inv_one, Units.val_neg, Units.val_one, map_neg,
    map_one, neg_one_mul, sub_eq_add_neg]

private theorem coeff_modFiveJacobi {e : ℕ} (he₁ : 1 ≤ e) (he₂ : e ≤ 4) (n : ℕ) :
    coeff n (formalQPochhammerProgression R 5 5 * formalQPochhammerProgression R (5 - e) 5 *
      formalQPochhammerProgression R e 5) =
      ∑ k ∈ Icc (-(n : ℤ)) n,
        if n = schurCharge (5 - 2 * (e : ℤ)) k then negOnePowCast R k else 0 := by
  let N := 2 * (n + 1)
  have hjet (r : ℕ) :
      jet R (n + 1) (formalQPochhammerProgression R r 5) =
        jet R (n + 1) (qPochhammer (X ^ r) (X ^ 5) N) :=
    jet_formalQPochhammerProgression_eq_qPochhammer r 5 (by norm_num; omega)
  have heq : jet R (n + 1)
      (formalQPochhammerProgression R 5 5 * formalQPochhammerProgression R (5 - e) 5 *
        formalQPochhammerProgression R e 5) =
      jet R (n + 1)
        ((qPochhammer (X ^ 5) (X ^ 5) N : R⟦X⟧) *
          qPochhammer (X ^ (5 - e)) (X ^ 5) N * qPochhammer (X ^ e) (X ^ 5) N) := by
    simp only [map_mul, hjet]
  rw [jet_eq_jet_iff.mp heq n (Nat.lt_succ_self n), coeff_modFiveJacobi_finite R (by omega)]
  symm
  apply sum_subset (Icc_subset_Icc (by omega) (by omega))
  intro k _ hk
  have hc₁ : (-3 : ℤ) ≤ 5 - 2 * (e : ℤ) := by omega
  have hc₂ : (5 : ℤ) - 2 * (e : ℤ) ≤ 3 := by omega
  exact ite_eq_right (lt_schurCharge_of_notMem_Icc hc₁ hc₂ hk).ne

/-- The first Schur theta series is the product over exponents congruent to `0, 2, 3` modulo
five. This is Jacobi's triple product with stride five and offset two. -/
theorem schurAlternatingSeries_eq_modFiveProduct :
    schurAlternatingSeries R = formalQPochhammerProgression R 5 5 *
      formalQPochhammerProgression R 3 5 * formalQPochhammerProgression R 2 5 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_schurAlternatingSeries]
  simpa only [show (5 : ℕ) - 2 = 3 by decide, show (5 : ℤ) - 2 * (2 : ℕ) = 1 by decide,
    schurCharge] using (coeff_modFiveJacobi R (e := 2) (by decide) (by decide) n).symm

/-- The second Schur theta series is the product over exponents congruent to `0, 1, 4` modulo
five. This is Jacobi's triple product with stride five and offset one. -/
theorem schurAlternatingSeriesTwo_eq_modFiveProduct :
    schurAlternatingSeriesTwo R = formalQPochhammerProgression R 5 5 *
      formalQPochhammerProgression R 4 5 * formalQPochhammerProgression R 1 5 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_schurAlternatingSeriesTwo]
  simpa only [show (5 : ℕ) - 1 = 4 by decide, show (5 : ℤ) - 2 * (1 : ℕ) = 3 by decide,
    schurCharge] using (coeff_modFiveJacobi R (e := 1) (by decide) (by decide) n).symm

private theorem pentagonalSeries_eq_prod_modFive :
    pentagonalSeries R = formalQPochhammerProgression R 1 5 *
      formalQPochhammerProgression R 2 5 * formalQPochhammerProgression R 3 5 *
      formalQPochhammerProgression R 4 5 * formalQPochhammerProgression R 5 5 := by
  simpa only [show ((5 : ℕ+) : ℕ) = 5 by decide, prod_range_succ, prod_range_zero, one_mul] using
    (prod_formalQPochhammerProgression_eq_pentagonalSeries (R := R) 5).symm

private theorem eq_invOfUnit_of_mul_product_eq {S A B : R⟦X⟧}
    (h : S * (A * B) = A) (hA : IsLeftRegular A) (hB : constantCoeff B = 1) :
    S = B.invOfUnit 1 := by
  have hSB : S * B = 1 := hA (by
    calc
      A * (S * B) = S * (A * B) := by ac_rfl
      _ = A * 1 := by rw [h, mul_one])
  exact left_inv_eq_right_inv hSB (mul_invOfUnit _ _ (by simpa using hB))

/-- The first formal Rogers–Ramanujan identity. Its denominator is the product of the
Euler factors in residue classes `1` and `4` modulo five. -/
theorem rogersRamanujanSeries_eq_invOfUnit_modFiveProduct :
    rogersRamanujanSeries R =
      (formalQPochhammerProgression R 1 5 * formalQPochhammerProgression R 4 5).invOfUnit 1 := by
  let A := formalQPochhammerProgression R 5 5 * formalQPochhammerProgression R 3 5 *
    formalQPochhammerProgression R 2 5
  let B := formalQPochhammerProgression R 1 5 * formalQPochhammerProgression R 4 5
  have heuler : pentagonalSeries R = A * B := by
    rw [pentagonalSeries_eq_prod_modFive]
    dsimp [A, B]
    ring
  have hA : constantCoeff A = 1 := by
    simp [A, constantCoeff_formalQPochhammerProgression]
  have hB : constantCoeff B = 1 := by
    simp [B, constantCoeff_formalQPochhammerProgression]
  have hreg : IsLeftRegular A :=
    isLeftRegular_of_mul_eq_one (invOfUnit_mul _ (1 : Rˣ) (by simpa using hA))
  refine eq_invOfUnit_of_mul_product_eq R ?_ hreg hB
  rw [← heuler, rogersRamanujanSeries_mul_pentagonalSeries,
    schurAlternatingSeries_eq_modFiveProduct]

/-- The second formal Rogers–Ramanujan identity. Its denominator is the product of the
Euler factors in residue classes `2` and `3` modulo five. -/
theorem rogersRamanujanSeriesTwo_eq_invOfUnit_modFiveProduct :
    rogersRamanujanSeriesTwo R =
      (formalQPochhammerProgression R 2 5 * formalQPochhammerProgression R 3 5).invOfUnit 1 := by
  let A := formalQPochhammerProgression R 5 5 * formalQPochhammerProgression R 4 5 *
    formalQPochhammerProgression R 1 5
  let B := formalQPochhammerProgression R 2 5 * formalQPochhammerProgression R 3 5
  have heuler : pentagonalSeries R = A * B := by
    rw [pentagonalSeries_eq_prod_modFive]
    dsimp [A, B]
    ring
  have hA : constantCoeff A = 1 := by
    simp [A, constantCoeff_formalQPochhammerProgression]
  have hB : constantCoeff B = 1 := by
    simp [B, constantCoeff_formalQPochhammerProgression]
  have hreg : IsLeftRegular A :=
    isLeftRegular_of_mul_eq_one (invOfUnit_mul _ (1 : Rˣ) (by simpa using hA))
  refine eq_invOfUnit_of_mul_product_eq R ?_ hreg hB
  rw [← heuler, rogersRamanujanSeriesTwo_mul_pentagonalSeries,
    schurAlternatingSeriesTwo_eq_modFiveProduct]

end TauCeti
