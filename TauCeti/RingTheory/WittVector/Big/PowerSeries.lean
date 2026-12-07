/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Teichmuller
public import TauCeti.RingTheory.PowerSeries.Jet
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Finite big Witt power-series comparison

For a commutative ring `R` and `N : ℕ`, `TauCeti.BigWitt.truncatedPowerSeriesEquiv` is the group
isomorphism from the additive group of big Witt vectors indexed by `{1, …, N}` to the
multiplicative group of constant-one units of `R[X]/(X ^ (N + 1))`, sending `(a_d)` to the class
of `∏_{d = 1}^N (1 - a_d X ^ d)⁻¹`.

The coordinates are recovered from the product one degree at a time, which gives the bijection
over every ring. Witt addition becomes multiplication because `X` times the logarithmic
derivative of the Euler product `∏_{d = 1}^N (1 - a_d X ^ d)` is, below degree `N + 1`, minus the
ghost series `∑_{n = 1}^N w_n(a) X ^ n`, and ghost components turn Witt addition into addition.
Over the integral polynomial ring `ℤ[X_r : r ∈ R]` a constant-one series is determined below
degree `N + 1` by its logarithmic derivative there, so the multiplicativity holds there, and it
specializes to `R` along `MvPolynomial.counit`. No hypothesis on `R` is needed.

## Main results

* `TauCeti.BigWitt.X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul`:
  `X E' ≡ -E ∑_{n = 1}^N w_n(a) X ^ n` modulo `X ^ (N + 1)` for the Euler product
  `E = ∏_{d = 1}^N (1 - a_d X ^ d)`.
* `TauCeti.BigWitt.jet_prodOneSubCMulXPow_add`: the Euler product of a sum of big Witt vectors is
  the product of their Euler products modulo `X ^ (N + 1)`.
* `TauCeti.BigWitt.truncatedPowerSeriesEquiv`: the group isomorphism
  `(W_{{1, …, N}}(R), +) ≃ (1 + X R[X]/(X ^ (N + 1)))ˣ`.
* `TauCeti.BigWitt.truncatedPowerSeriesEquiv_teichmuller_inv`: the Teichmüller representative of
  `r` corresponds to `(1 - r X)⁻¹`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, arXiv:1006.3125v3, Proposition 1.14, pp. 14–15.
-/

public section

open scoped PowerSeries Polynomial
open Finset PowerSeries

namespace TauCeti.BigWitt

variable {R : Type*} [CommRing R]

/-! ### The logarithmic derivative of the Euler product -/

/-- `X` times the derivative of one Euler denominator `1 - c X ^ d`, plus the denominator times
`∑_{i = 1}^N d c^i X^(d i)`, is the single term `-d (c X ^ d) ^ (N + 1)`. -/
private theorem X_mul_derivative_one_sub_C_mul_X_pow_add (N : ℕ) {d : ℕ} (hd : 0 < d) (c : R) :
    X * d⁄dX (1 - C c * X ^ d) + (1 - C c * X ^ d) *
        ∑ i ∈ Ioc 0 N, C ((d : R) * c ^ i) * X ^ (d * i) =
      -(C (d : R) * (C c * X ^ d) ^ (N + 1)) := by
  have hX : X * d⁄dX (C c * X ^ d : R⟦X⟧) = C (d : R) * (C c * X ^ d) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, derivative_X_pow, smul_eq_mul,
      Nat.add_sub_cancel, pow_succ]
    ring
  -- the geometric sum telescopes against the denominator
  have hsum (M : ℕ) : (1 - C c * X ^ d) * ∑ i ∈ Ioc 0 M, C ((d : R) * c ^ i) * X ^ (d * i) =
      C (d : R) * ((C c * X ^ d) - (C c * X ^ d) ^ (M + 1)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le M), mul_add, ih]
      simp only [map_mul, map_pow, pow_mul]
      ring
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, hX, hsum]
  ring

/-- Below degree `N + 1`, the sum over `d` of the geometric series `∑_{i = 1}^N d a_d^i X^(d i)`
is the ghost series `∑_{n = 1}^N w_n(a) X ^ n`. -/
private theorem coeff_sum_sum_C_mul_X_pow {N n : ℕ} (hn : n ≤ N) (a : ℕ → R) :
    coeff n (∑ d ∈ Ioc 0 N, ∑ i ∈ Ioc 0 N, C ((d : R) * a d ^ i) * X ^ (d * i)) =
      coeff n (∑ m ∈ Ioc 0 N, C (ghostPolynomial m a) * X ^ m) := by
  simp only [map_sum, coeff_C_mul_X_pow, sum_ite_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · refine (sum_eq_zero fun d hd ↦ sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ ?_).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd (mem_Ioc.mp h).1 (lt_irrefl 0)).symm
    have := (mem_Ioc.mp hd).1
    have := (mem_Ioc.mp hi).1
    exact absurd h (by positivity)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioc.mpr ⟨hn₀, hn⟩) h, ghostPolynomial_eq_sum,
    ← sum_filter_add_sum_filter_not (Ioc 0 N) (· ∣ n)]
  -- the indices `d ≤ N` dividing `n` are exactly the divisors of `n`
  have hdiv : {d ∈ Ioc 0 N | d ∣ n} = n.divisors := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hn₀.ne'⟩, fun ⟨hd, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos hd hn₀, (Nat.le_of_dvd hn₀ hd).trans hn⟩, hd⟩⟩
  rw [hdiv, sum_eq_zero (s := {d ∈ Ioc 0 N | ¬d ∣ n}), add_zero]
  · refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hd₀ := Nat.pos_of_mem_divisors hd
    simp only [Nat.mul_left_cancel_iff hd₀, sum_ite_eq, mem_Ioc, Nat.mul_div_cancel_left j hd₀]
    exact ite_eq_left_iff.mpr fun h ↦
      absurd ⟨Nat.pos_of_mul_pos_left hn₀, (Nat.le_mul_of_pos_left j hd₀).trans hn⟩ h
  · intro d hd
    exact sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ (mem_filter.mp hd).2

/-- **The logarithmic derivative of the Euler product.** Below degree `N + 1`, `X` times the
derivative of `E = ∏_{d = 1}^N (1 - a_d X ^ d)` is `-E` times the ghost series
`∑_{n = 1}^N w_n(a) X ^ n`, over every commutative ring. -/
theorem X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul (N : ℕ) (a : ℕ → R) :
    X ^ (N + 1) ∣ X * d⁄dX (prodOneSubCMulXPow N a) +
      prodOneSubCMulXPow N a * ∑ n ∈ Ioc 0 N, C (ghostPolynomial n a) * X ^ n := by
  set H : ℕ → R⟦X⟧ := fun d ↦ ∑ i ∈ Ioc 0 N, C ((d : R) * a d ^ i) * X ^ (d * i)
  have hprod : X ^ (N + 1) ∣ X * d⁄dX (prodOneSubCMulXPow N a) -
      prodOneSubCMulXPow N a * ∑ d ∈ Ioc 0 N, -H d := by
    rw [prodOneSubCMulXPow_eq_prod]
    refine X_pow_dvd_X_mul_derivative_prod_sub_mul_sum fun d hd ↦ ?_
    rw [mul_neg, sub_neg_eq_add, X_mul_derivative_one_sub_C_mul_X_pow_add N (mem_Ioc.mp hd).1,
      dvd_neg, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_pow_self X (mem_Ioc.mp hd).1.ne') _) _) _
  have hghost : X ^ (N + 1) ∣ ∑ d ∈ Ioc 0 N, H d - ∑ n ∈ Ioc 0 N,
      C (ghostPolynomial n a) * X ^ n := X_pow_dvd_iff.mpr fun m hm ↦ by
    rw [map_sub, sub_eq_zero]
    exact coeff_sum_sum_C_mul_X_pow (Nat.lt_succ_iff.mp hm) a
  rw [sum_neg_distrib, mul_neg, sub_neg_eq_add] at hprod
  convert dvd_sub hprod (dvd_mul_of_dvd_right hghost (prodOneSubCMulXPow N a)) using 1
  ring

/-! ### The group law -/

/-- The ghost series of a sum of big Witt vectors is the sum of their ghost series. -/
private theorem sum_C_ghostPolynomial_add {N : ℕ} (x y : BigWittVector (TruncationSet.Ioc N) R) :
    ∑ n ∈ Ioc 0 N, C (ghostPolynomial n (x + y).coeff) * X ^ n =
      ∑ n ∈ Ioc 0 N, C (ghostPolynomial n x.coeff) * X ^ n +
        ∑ n ∈ Ioc 0 N, C (ghostPolynomial n y.coeff) * X ^ n := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  have h := congrFun (map_add BigWittVector.ghostMap x y)
    ⟨n, TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hn)⟩
  simp only [BigWittVector.ghostMap_apply, Pi.add_apply] at h
  rw [h, map_add, add_mul]

/-- The group law over a ring with unique division by positive integers, where a constant-one
series is determined below degree `N + 1` by its logarithmic derivative there. -/
private theorem jet_prodOneSubCMulXPow_add_of_hasUniqueDiv [HasUniqueDiv R] (N : ℕ)
    (x y : BigWittVector (TruncationSet.Ioc N) R) :
    jet R (N + 1) (prodOneSubCMulXPow N (x + y).coeff) =
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff * prodOneSubCMulXPow N y.coeff) := by
  set G : BigWittVector (TruncationSet.Ioc N) R → R⟦X⟧ :=
    fun z ↦ ∑ n ∈ Ioc 0 N, C (ghostPolynomial n z.coeff) * X ^ n
  have hG (z : BigWittVector (TruncationSet.Ioc N) R) : constantCoeff (-G z) = 0 := by
    simp only [G, map_neg, map_sum, map_mul, constantCoeff_C, map_pow, constantCoeff_X]
    exact neg_eq_zero.mpr (sum_eq_zero fun n hn ↦ by simp [(mem_Ioc.mp hn).1.ne'])
  -- both sides solve `X F' = -F (G x + G y)` below degree `N + 1`
  have hcoeff {F : R⟦X⟧} (h : X ^ (N + 1) ∣ X * d⁄dX F + F * (G x + G y)) :
      ∀ k < N + 1, coeff k (X * d⁄dX F) = coeff k (F * -(G x + G y)) := fun k hk ↦ by
    rw [mul_neg, ← sub_eq_zero, map_neg, sub_neg_eq_add, ← map_add]
    exact X_pow_dvd_iff.mp h k hk
  have hadd : G (x + y) = G x + G y := sum_C_ghostPolynomial_add x y
  have hx := X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul N x.coeff
  have hy := X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul N y.coeff
  refine jet_eq_jet_iff.mpr fun k hk ↦ coeff_eq_coeff_of_X_mul_derivative_eq_mul_of_lt
    (by rw [← hadd]; exact hG (x + y)) (hcoeff ?_) (hcoeff ?_) (by simp) hk
  · rw [← hadd]
    exact X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul N (x + y).coeff
  · convert dvd_add (dvd_mul_of_dvd_left hx (prodOneSubCMulXPow N y.coeff))
      (dvd_mul_of_dvd_right hy (prodOneSubCMulXPow N x.coeff)) using 1
    rw [X_mul_derivative_mul]
    ring

/-- **The group law of the Euler product.** Modulo `X ^ (N + 1)`, the Euler product
`∏_{d = 1}^N (1 - a_d X ^ d)` of the coordinates of a sum of big Witt vectors is the product of the
Euler products of the summands, over every commutative ring. -/
theorem jet_prodOneSubCMulXPow_add (N : ℕ) (x y : BigWittVector (TruncationSet.Ioc N) R) :
    jet R (N + 1) (prodOneSubCMulXPow N (x + y).coeff) = jet R (N + 1)
      (prodOneSubCMulXPow N x.coeff) * jet R (N + 1) (prodOneSubCMulXPow N y.coeff) := by
  -- specialize the identity over the integral polynomial ring along the counit
  let φ := MvPolynomial.counit R
  obtain ⟨x, rfl⟩ := BigWittVector.map_surjective φ (MvPolynomial.counit_surjective R) x
  obtain ⟨y, rfl⟩ := BigWittVector.map_surjective φ (MvPolynomial.counit_surjective R) y
  have hmap (z : BigWittVector (TruncationSet.Ioc N) (MvPolynomial R ℤ)) :
      jet R (N + 1) (prodOneSubCMulXPow N (BigWittVector.map φ z).coeff) =
        AdjoinRoot.map φ (Polynomial.X ^ (N + 1)) (Polynomial.X ^ (N + 1)) (by simp)
          (jet _ (N + 1) (prodOneSubCMulXPow N z.coeff)) := by
    rw [map_jet, map_prodOneSubCMulXPow, prodOneSubCMulXPow_eq_prod]
    simp [BigWittVector.coeff_map]
  rw [← map_add, hmap, hmap, hmap, jet_prodOneSubCMulXPow_add_of_hasUniqueDiv, map_mul, map_mul]

/-! ### The group isomorphism -/

-- The injectivity proof is used to construct the public equivalence below.
private theorem eulerProduct_injective (N : ℕ) :
    Function.Injective (fun x : BigWittVector (TruncationSet.Ioc N) R ↦
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff)) := by
  intro x y h
  apply BigWittVector.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ TruncationSet.Ioc N
    · obtain ⟨h₀, hN⟩ := TruncationSet.mem_Ioc.mp hn
      have hc := jet_eq_jet_iff.mp h n (Nat.lt_succ_of_le hN)
      rw [coeff_prodOneSubCMulXPow _ n h₀ hN, coeff_prodOneSubCMulXPow _ n h₀ hN,
        prodOneSubCMulXPow_congr (n - 1) fun d hd ↦ ih d (by have := (mem_Ioc.mp hd).2; lia)] at hc
      exact sub_right_inj.mp hc
    · rw [x.coeff_eq_zero_of_notMem _ hn, y.coeff_eq_zero_of_notMem _ hn]

private noncomputable def eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    jetOneUnits R N := by
  let h : IsUnit (jet R (N + 1) (prodOneSubCMulXPow N x.coeff)) :=
    (isUnit_iff_constantCoeff.mpr ((constantCoeff_prodOneSubCMulXPow N x.coeff).symm ▸
      isUnit_one)).map (jet R (N + 1))
  refine ⟨h.unit, (mem_jetOneUnits_iff N _).mpr ?_⟩
  rw [h.unit_spec, jetConstantCoeff_jet, constantCoeff_prodOneSubCMulXPow]

private theorem coe_eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(eulerUnit N x).val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff) :=
  IsUnit.unit_spec _

private theorem eulerUnit_add (N : ℕ) (x y : BigWittVector (TruncationSet.Ioc N) R) :
    eulerUnit N (x + y) = eulerUnit N x * eulerUnit N y :=
  Subtype.ext (Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, coe_eulerUnit, jet_prodOneSubCMulXPow_add]))

/-- The map `(a_d) ↦ ∏_{d = 1}^N (1 - a_d X ^ d)⁻¹`, as an additive homomorphism. -/
private noncomputable def eulerHom (N : ℕ) :
    BigWittVector (TruncationSet.Ioc N) R →+ Additive (jetOneUnits R N) :=
  AddMonoidHom.mk' (fun x ↦ Additive.ofMul (eulerUnit N x)⁻¹)
    fun x y ↦ by rw [eulerUnit_add, mul_inv, ofMul_mul]

private theorem eulerHom_bijective (N : ℕ) :
    Function.Bijective (eulerHom (R := R) N) := by
  refine ⟨fun x y h ↦ eulerProduct_injective N ?_, fun u ↦ ?_⟩
  · simpa only [coe_eulerUnit] using congrArg (fun z : jetOneUnits R N ↦ z.val.val)
      (inv_injective (Additive.ofMul.injective h))
  obtain ⟨f, hf⟩ := jet_surjective (R := R) (N := N + 1) (u.toMul⁻¹).val.val
  have hc : constantCoeff f = 1 := by
    rw [← jetConstantCoeff_jet N, hf, jetConstantCoeff_val_jetOneUnits]
  obtain ⟨a, ha⟩ := exists_prodOneSubCMulXPow N f hc
  refine ⟨BigWittVector.mk' a, Additive.toMul.injective (inv_injective ?_)⟩
  simp only [eulerHom, AddMonoidHom.mk'_apply, toMul_ofMul, inv_inv]
  apply Subtype.ext (Units.ext _)
  rw [coe_eulerUnit, prodOneSubCMulXPow_congr N (fun d hd ↦
    BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd))), ha, hf]

/-- **The big Witt power-series comparison.** The group isomorphism from the additive group of big
Witt vectors indexed by `{1, …, N}` to the multiplicative group of constant-one units of
`R[X]/(X ^ (N + 1))`, sending `(a_d)` to the class of `∏_{d = 1}^N (1 - a_d X ^ d)⁻¹`
(Hesselholt, Proposition 1.14). -/
noncomputable def truncatedPowerSeriesEquiv (R : Type*) [CommRing R] (N : ℕ) :
    BigWittVector (TruncationSet.Ioc N) R ≃+ Additive (jetOneUnits R N) :=
  AddEquiv.ofBijective (eulerHom N) (eulerHom_bijective N)

-- Use this only for explicit rewrites so the public simp lemmas retain the equivalence.
private theorem truncatedPowerSeriesEquiv_eq_inv_eulerUnit (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (truncatedPowerSeriesEquiv R N x).toMul = (eulerUnit N x)⁻¹ := by
  rw [truncatedPowerSeriesEquiv, AddEquiv.ofBijective_apply, eulerHom, AddMonoidHom.mk'_apply,
    toMul_ofMul]

/-- The reciprocal of the image under `truncatedPowerSeriesEquiv` is the product of the
Euler denominators in the jet algebra. -/
@[simp] theorem truncatedPowerSeriesEquiv_apply_inv (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑((truncatedPowerSeriesEquiv R N x).toMul.val⁻¹) :
      AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
        ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d) := by
  have hinv : (truncatedPowerSeriesEquiv R N x).toMul.val⁻¹ = (eulerUnit N x).val := by
    rw [truncatedPowerSeriesEquiv_eq_inv_eulerUnit, Subgroup.coe_inv, inv_inv]
  rw [hinv, coe_eulerUnit, jet_prodOneSubCMulXPow]

/-- The image under `truncatedPowerSeriesEquiv` cancels the product of its Euler denominators. -/
@[simp] theorem truncatedPowerSeriesEquiv_apply_mul_prod (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(truncatedPowerSeriesEquiv R N x).toMul.val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) *
      (∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d)) = 1 := by
  rw [← truncatedPowerSeriesEquiv_apply_inv]
  exact Units.mul_inv _

-- Keep the product criterion out of simp: `AddEquiv.symm_apply_eq` gives a shorter normal form.
/-- The inverse of `truncatedPowerSeriesEquiv` recovers exactly the coordinates whose Euler
denominators multiply to the reciprocal of the given unit. -/
theorem truncatedPowerSeriesEquiv_symm_apply_eq_iff {N : ℕ} {u : Additive (jetOneUnits R N)}
    {x : BigWittVector (TruncationSet.Ioc N) R} :
    (truncatedPowerSeriesEquiv R N).symm u = x ↔
      (↑(u.toMul.val⁻¹) : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
        ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d) := by
  rw [AddEquiv.symm_apply_eq, ← truncatedPowerSeriesEquiv_apply_inv]
  exact ⟨fun h ↦ by rw [h], fun h ↦
    Additive.toMul.injective (Subtype.ext (inv_injective (Units.ext h)))⟩

/-- **The power series of a Teichmüller representative.** The Teichmüller representative of `r`
corresponds to `(1 - r X)⁻¹`. It is not a `simp` lemma: `truncatedPowerSeriesEquiv_apply_inv`
already rewrites its left-hand side. -/
theorem truncatedPowerSeriesEquiv_teichmuller_inv (N : ℕ) (r : R) :
    (↑((truncatedPowerSeriesEquiv R N (BigWittVector.teichmuller _ r)).toMul.val⁻¹) :
      AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) = 1 - AdjoinRoot.of _ r * AdjoinRoot.root _ := by
  rw [truncatedPowerSeriesEquiv_apply_inv]
  rcases N with _ | N
  · -- modulo `X ^ 1` the class of `X` vanishes and the product is empty
    have h : AdjoinRoot.root (Polynomial.X ^ (0 + 1) : R[X]) = 0 := by
      rw [← AdjoinRoot.mk_X, zero_add, pow_one, AdjoinRoot.mk_self]
    simp [h]
  rw [prod_eq_single_of_mem 1 (by simp) fun d _ hd1 ↦ by
    simp [BigWittVector.coeff_teichmuller_of_ne_one hd1]]
  simp [jet_apply, BigWittVector.coeff_one_teichmuller]

end TauCeti.BigWitt
