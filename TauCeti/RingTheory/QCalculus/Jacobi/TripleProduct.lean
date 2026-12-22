/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.PiTopology
public import Mathlib.Data.Int.Interval
import TauCeti.Data.Int.MulPred
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.QCalculus.Jet

/-!
# Formal Jacobi triple product

For a commutative ring `R` and a unit `a : Rˣ`, the quadratic Jacobi identity in `R⟦X⟧` is

$$\prod_{n\ge 0}(1-X^{2n+2})(1+aX^{2n+1})(1+a^{-1}X^{2n+1})
  = \sum_{k\in\mathbb Z} a^k X^{k^2}.$$

The triangular form is

$$\prod_{n\ge 0}(1-X^{n+1})(1+aX^{n+1})(1+a^{-1}X^n)
  = \sum_{k\in\mathbb Z} a^k X^{k(k+1)/2}.$$

## Main results

* `Units.coeff_jacobiTripleProduct_progression` computes each coefficient for an arithmetic
  progression of exponents without a topology on `R`.
* `Units.coeff_jacobiTripleProduct` and `Units.coeff_jacobiTripleProduct_triangular` are the
  quadratic and triangular specializations.
* `Units.exists_hasProd_hasSum_jacobiTripleProduct_progression`,
  `Units.exists_hasProd_hasSum_jacobiTripleProduct` and
  `Units.exists_hasProd_hasSum_jacobiTripleProduct_triangular` give a common limit of the product
  and sum in the coefficientwise topology for any topology on `R`.
* `TauCeti.Diophantine.jacobiTripleProduct_progression`,
  `TauCeti.Diophantine.jacobiTripleProduct` and
  `TauCeti.Diophantine.jacobiTripleProduct_triangular` identify the product limit with the `tsum`
  of the bilateral series when `R` is Hausdorff.

The proof uses the finite bilateral form of Cauchy's q-binomial theorem and passes to the limit
by truncating to each coefficient. Chu gives the finite identity and its analytic limit in
equations (5)–(6).

## References

* G. E. Andrews, *A simple proof of Jacobi's triple product identity* (statement reference).
* W. Chu, [*Abel's lemma on summation by parts and basic hypergeometric series*](https://www.sciencedirect.com/science/article/pii/S0196885807000693),
  §1, equations (5)–(6).
* Axiom Math, `RogersRamanujan-artifacts`,
  [`jacobi-triple-product/solution.lean`](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean#L1945-L1948)
  (universal formal identity as a statement reference).
-/

public noncomputable section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

private theorem ofPowerSeries_monomial (A : Type*) [CommRing A] (u : Aˣ) (m : ℕ) :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.C (u : A) * PowerSeries.X ^ m) =
      ↑(Units.map (HahnSeries.C : A →+* HahnSeries ℤ A).toMonoidHom u *
        (LaurentSeries.unitX : (HahnSeries ℤ A)ˣ) ^ (m : ℤ)) := by
  simp only [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, Units.val_mul,
    LaurentSeries.val_unitX_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

private def triangularCharge (d e : ℕ) (k : ℤ) : ℤ :=
  (d : ℤ) * (k * (k + 1) / 2) - (e : ℤ) * k

private theorem triangularCharge_nonneg {d e : ℕ} (he : e ≤ d) (k : ℤ) :
    0 ≤ triangularCharge d e k := by
  have hrs := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self k)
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
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hrs := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self k)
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
        nlinarith
      have hE := mul_le_mul_of_nonneg_right he' hk
      have hD := mul_le_mul_of_nonneg_left hT hd0
      have hd'₀ : 0 ≤ (d : ℤ) - 1 := sub_nonneg.mpr hd'
      have hk₂ : 0 ≤ k - 1 := sub_nonneg.mpr hk₁
      nlinarith [mul_nonneg hd'₀ hk₂]
    · rw [abs_of_neg hk]
      have hT : -k - 1 ≤ k * (k + 1) / 2 := by
        have hh := Int.zero_le_mul_sub_one (-k - 1)
        nlinarith
      have hk₁ : 0 ≤ -k - 1 := by omega
      have hD := mul_le_mul_of_nonneg_left hT hd0
      have hE := mul_nonpos_of_nonneg_of_nonpos he0 hk.le
      nlinarith [mul_le_mul_of_nonneg_right hd' hk₁]
  have hcast : (k.natAbs : ℤ) ≤ ((triangularCharge d e k).toNat : ℤ) + 1 := by
    rwa [Int.toNat_of_nonneg hpos]
  exact_mod_cast hcast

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
  let v : (HahnSeries ℤ R)ˣ := LaurentSeries.unitX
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
    simp only [φ, q, v, HahnSeries.ofPowerSeries_X_pow, LaurentSeries.val_unitX_zpow]
  have hc (k : ℤ) : φ (chargeTerm a d e k) =
      (↑(s ^ k) : HahnSeries ℤ R) * (↑q : HahnSeries ℤ R) ^ (k * (k + 1) / 2).toNat := by
    rw [chargeTerm, ofPowerSeries_monomial, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    dsimp only [s, q]
    rw [map_zpow Cᵤ a k, mul_zpow, ← zpow_natCast (v ^ (d : ℤ)), ← zpow_mul, ← zpow_mul,
      mul_assoc, ← zpow_add, Int.toNat_of_nonneg
        (Int.ediv_nonneg (by simpa [mul_comm] using Int.zero_le_mul_sub_one (k + 1)) (by decide)),
      Int.toNat_of_nonneg (triangularCharge_nonneg he k)]
    congr 2
    unfold triangularCharge
    ring
  have hφ : Function.Injective φ := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
  apply hφ
  simp only [map_mul, map_prod, map_sum, hu, hl, hc, map_gaussianBinomial, hq]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
    prod_one_add_mul_pow_eq_sum_bilateral_gaussianBinomial (↑q : HahnSeries ℤ R) s N

private def jacobiFactor {R : Type*} [CommRing R] (a : Rˣ) (d e i : ℕ) : R⟦X⟧ :=
  (1 - (X ^ d) ^ (i + 1)) * upperFactor a d e i * lowerFactor a d e i

private theorem jet_charge_zero {R : Type*} [CommRing R] (a : Rˣ) {d e D : ℕ} {k : ℤ}
    (hk : D ≤ (triangularCharge d e k).toNat) : jet R D (chargeTerm a d e k) = 0 := by
  rw [chargeTerm, map_mul, jet_X_pow_eq_zero_of_le hk, mul_zero]

private theorem jet_prod_jacobi_eq_sum {R : Type*} [CommRing R] (a : Rˣ)
    {d e D N : ℕ} (hd : 0 < d) (he : e ≤ d) (hN : 2 * D ≤ N) :
    jet R D (∏ i ∈ range N, jacobiFactor a d e i) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, jet R D (chargeTerm a d e k) := by
  have hlength : ((N : ℤ) + 1 - -(N : ℤ)).toNat = N + N + 1 := by omega
  rw [Int.Icc_eq_finset_map, Finset.sum_map, hlength]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    add_comm (-(N : ℤ)), ← sub_eq_add_neg]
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

private theorem coeff_prod_jacobi_eq_sum {R : Type*} [CommRing R] (a : Rˣ)
    {d e : ℕ} (hd : 0 < d) (he : e ≤ d) (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n (∏ i ∈ range N, jacobiFactor a d e i) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, coeff n (chargeTerm a d e k) := by
  dsimp only
  have hjet := jet_prod_jacobi_eq_sum a hd he (D := n + 1)
    (N := 2 * (n + 1)) le_rfl
  rw [← map_sum] at hjet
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
  have h := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self k)
  have he : triangularCharge 2 1 k = k ^ 2 := by unfold triangularCharge; push_cast; nlinarith
  rw [he, ← Int.natCast_inj]
  simp [Int.toNat_of_nonneg (sq_nonneg k), sq_abs]

variable {R : Type*} [CommRing R]

private theorem jacobiFactor_quadratic (a : Rˣ) : jacobiFactor a 2 1 = fun n : ℕ ↦
    (1 - X ^ (2 * n + 2)) * (1 + C (a : R) * X ^ (2 * n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ (2 * n + 1)) := by
  funext n
  simp only [jacobiFactor, upperFactor, lowerFactor, ← pow_mul]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc (by decide : 1 ≤ 2)]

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

end TauCeti

namespace Units

open TauCeti

variable {R : Type*} [CommRing R]

/-- The finite coefficient form of Jacobi's triple product with positive stride `d` and
offset `e ≤ d`. Its three factor exponents are `d(i+1)`, `d(i+1)-e` and `di+e`. -/
theorem coeff_jacobiTripleProduct_progression (a : Rˣ) {d e : ℕ} (hd : 0 < d) (he : e ≤ d)
    (n : ℕ) :
    let N := 2 * (n + 1)
    coeff n (∏ i ∈ range N, (1 - X ^ (d * (i + 1))) *
        (1 + C (a : R) * X ^ (d * (i + 1) - e)) * (1 + C (↑(a⁻¹) : R) * X ^ (d * i + e))) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        coeff n (C (↑(a ^ k) : R) * X ^ (((d : ℤ) * (k * (k + 1) / 2) - (e : ℤ) * k).toNat)) := by
  simpa only [jacobiFactor, upperFactor, lowerFactor, chargeTerm, triangularCharge, ← pow_mul] using
    coeff_prod_jacobi_eq_sum a hd he n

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

/-- The Jacobi product with positive stride `d` and offset `e ≤ d` and its bilateral series
have a common coefficientwise limit. -/
theorem exists_hasProd_hasSum_jacobiTripleProduct_progression (a : Rˣ) {d e : ℕ}
    (hd : 0 < d) (he : e ≤ d) :
    ∃ G : R⟦X⟧,
      HasProd (fun i : ℕ ↦ (1 - X ^ (d * (i + 1))) *
        (1 + C (a : R) * X ^ (d * (i + 1) - e)) * (1 + C (↑(a⁻¹) : R) * X ^ (d * i + e))) G ∧
      HasSum (fun k : ℤ ↦ C (↑(a ^ k) : R) *
        X ^ (((d : ℤ) * (k * (k + 1) / 2) - (e : ℤ) * k).toNat)) G := by
  obtain ⟨G, hprod, hsum⟩ := hasProd_hasSum_jacobi a hd he
  exact ⟨G, hprod.congr_fun fun i ↦ by simp only [jacobiFactor, upperFactor, lowerFactor, pow_mul],
    hsum.congr_fun fun k ↦ by simp only [chargeTerm, triangularCharge]⟩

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

end Units

namespace TauCeti.Diophantine

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Jacobi's formal triple product with positive stride `d` and offset `e ≤ d` over a Hausdorff
coefficient ring. -/
theorem jacobiTripleProduct_progression [T2Space R] {a : Rˣ} {d e : ℕ}
    (hd : 0 < d) (he : e ≤ d) :
    HasProd (fun i : ℕ ↦ (1 - X ^ (d * (i + 1))) *
      (1 + C (a : R) * X ^ (d * (i + 1) - e)) * (1 + C (↑(a⁻¹) : R) * X ^ (d * i + e)))
      (∑' k : ℤ, C (↑(a ^ k) : R) *
        X ^ (((d : ℤ) * (k * (k + 1) / 2) - (e : ℤ) * k).toNat)) := by
  obtain ⟨G, hprod, hsum⟩ := a.exists_hasProd_hasSum_jacobiTripleProduct_progression hd he
  exact hsum.tsum_eq.symm ▸ hprod

/-- Jacobi's formal triple product with quadratic exponents. -/
theorem jacobiTripleProduct [T2Space R] {a : Rˣ} :
    HasProd (fun n : ℕ ↦ (1 - X ^ (2 * n + 2)) * (1 + C (a : R) * X ^ (2 * n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ (2 * n + 1)))
      (∑' k : ℤ, C (↑(a ^ k) : R) * X ^ (k.natAbs ^ 2)) := by
  obtain ⟨G, hprod, hsum⟩ := a.exists_hasProd_hasSum_jacobiTripleProduct
  exact hsum.tsum_eq.symm ▸ hprod

/-- Jacobi's formal triple product with triangular exponents. -/
theorem jacobiTripleProduct_triangular [T2Space R] {a : Rˣ} :
    HasProd (fun n : ℕ ↦ (1 - X ^ (n + 1)) * (1 + C (a : R) * X ^ (n + 1)) *
      (1 + C (↑(a⁻¹) : R) * X ^ n))
      (∑' k : ℤ, C (↑(a ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat)) := by
  obtain ⟨G, hprod, hsum⟩ := a.exists_hasProd_hasSum_jacobiTripleProduct_triangular
  exact hsum.tsum_eq.symm ▸ hprod

end TauCeti.Diophantine
