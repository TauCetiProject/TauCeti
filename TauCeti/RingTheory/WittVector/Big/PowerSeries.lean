/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Teichmuller
public import TauCeti.RingTheory.PowerSeries.Jet.Expand

import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The big Witt power-series comparison

For a commutative ring `R` and `N : ℕ`, `TauCeti.BigWitt.truncatedPowerSeriesEquiv` is the group
isomorphism from the additive group of big Witt vectors indexed by `{1, …, N}` to the
multiplicative group of constant-one units of `R[X]/(X ^ (N + 1))`, sending `(a_d)` to the class
of `∏_{d = 1}^N (1 - a_d X ^ d)⁻¹`. These finite comparisons are compatible with reduction to
smaller `N` and natural in `R`, and in the limit they give
`TauCeti.BigWitt.powerSeriesEquiv`, the group isomorphism from the additive group of big Witt
vectors indexed by all positive integers to the multiplicative group of power series with constant
coefficient one, sending `(a_d)` to `∏_{d ≥ 1} (1 - a_d X ^ d)⁻¹`.

The coordinates are recovered from the product one degree at a time, which gives the bijection
over every ring. Witt addition becomes multiplication because `X` times the logarithmic
derivative of the Euler product `∏_{d = 1}^N (1 - a_d X ^ d)` is, below degree `N + 1`, minus the
ghost series `∑_{n = 1}^N w_n(a) X ^ n`, and ghost components turn Witt addition into addition.
Over the integral polynomial ring `ℤ[X_r : r ∈ R]` a constant-one series is determined below
degree `N + 1` by its logarithmic derivative there, so the multiplicativity holds there, and it
specializes to `R` along `MvPolynomial.counit`. No hypothesis on `R` is needed.

In the infinite product the factor of index `d` changes no coefficient of degree below `d`, so the
coefficient of degree `n` is that of the finite product up to `n`; the reductions of the product
modulo `X ^ (N + 1)` are then the finite comparisons of the restrictions to `{1, …, N}`, and the
group law, injectivity and surjectivity follow from the finite ones.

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
* `TauCeti.BigWitt.algHomOfDvd_truncatedPowerSeriesEquiv` and
  `TauCeti.BigWitt.map_truncatedPowerSeriesEquiv`: the finite comparison commutes with reduction
  modulo `X ^ (M + 1)`, `M ≤ N`, and with coefficient maps.
* `TauCeti.BigWitt.powerSeriesEquiv`: the group isomorphism
  `(W_{{1, 2, …}}(R), +) ≃ (1 + X R⟦X⟧)ˣ`, with the product formula
  `TauCeti.BigWitt.coe_powerSeriesEquiv_inv`, its coefficients
  `TauCeti.BigWitt.coeff_powerSeriesEquiv_inv` and `TauCeti.BigWitt.jet_powerSeriesEquiv_inv`,
  its reductions
  `TauCeti.BigWitt.jet_powerSeriesEquiv`, its naturality `TauCeti.BigWitt.map_powerSeriesEquiv`
  and the Teichmüller value `TauCeti.BigWitt.powerSeriesEquiv_teichmuller_inv`.
* `TauCeti.BigWitt.jetExpand_truncatedPowerSeriesEquiv` and
  `TauCeti.BigWitt.expand_powerSeriesEquiv`: Verschiebung corresponds to substitution of `X ^ n`
  on truncated and formal power series.
* `TauCeti.BigWitt.rescale_powerSeriesEquiv`: multiplication by a Teichmüller representative
  corresponds to rescaling the variable.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, arXiv:1006.3125v3, Proposition 1.14,
  Addendum 1.16 and Example 1.17, pp. 14–15.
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
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, map_mul]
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
  refine BigWittVector.ext fun n ↦ ?_
  by_cases hn : n ∈ TruncationSet.Ioc N
  · obtain ⟨h₀, hN⟩ := TruncationSet.mem_Ioc.mp hn
    exact jet_prodOneSubCMulXPow_eq_jet_iff.mp h n h₀ hN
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

/-! ### Reduction and coefficient maps -/

/-- On a big Witt vector indexed by a truncation set containing `{1, …, N}`, the Euler product up
to `N` only sees the coordinates of the restriction to `{1, …, N}`. -/
private theorem prodOneSubCMulXPow_coeff_restrict {S : TruncationSet} {N : ℕ}
    (h : TruncationSet.Ioc N ≤ S) (x : BigWittVector S R) :
    prodOneSubCMulXPow N (BigWittVector.restrict h x).coeff = prodOneSubCMulXPow N x.coeff :=
  prodOneSubCMulXPow_congr N fun _ hd ↦
    BigWittVector.coeff_restrict_of_mem h x (TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd))

/-- A ring map of jet algebras sending the Euler denominators of `x` to those of `y` sends the
image of `x` under `truncatedPowerSeriesEquiv` to the image of `y`. -/
private theorem apply_truncatedPowerSeriesEquiv_of_apply_prod {R' : Type*} [CommRing R'] {M N : ℕ}
    (φ : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X]) →+* AdjoinRoot (Polynomial.X ^ (M + 1) : R'[X]))
    (x : BigWittVector (TruncationSet.Ioc N) R) (y : BigWittVector (TruncationSet.Ioc M) R')
    (h : φ (jet R (N + 1) (prodOneSubCMulXPow N x.coeff)) =
      jet R' (M + 1) (prodOneSubCMulXPow M y.coeff)) :
    φ (truncatedPowerSeriesEquiv R N x).toMul.val =
      (truncatedPowerSeriesEquiv R' M y).toMul.val := by
  refine Units.mul_inv_eq_one.mp ?_
  rw [truncatedPowerSeriesEquiv_apply_inv, ← jet_prodOneSubCMulXPow, ← h,
    jet_prodOneSubCMulXPow, ← truncatedPowerSeriesEquiv_apply_inv, ← map_mul, Units.mul_inv,
    map_one]

/-- **Reduction of the finite power-series comparison.** For `M ≤ N`, the reduction modulo
`X ^ (M + 1)` of the image of `x` is the image of the restriction of `x` to `{1, …, M}`. -/
@[simp] theorem algHomOfDvd_truncatedPowerSeriesEquiv {M N : ℕ} (h : M ≤ N)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    AdjoinRoot.algHomOfDvd R (Polynomial.X ^ (N + 1) : R[X]) (Polynomial.X ^ (M + 1))
        (pow_dvd_pow Polynomial.X (Nat.succ_le_succ h))
        (truncatedPowerSeriesEquiv R N x).toMul.val =
      (truncatedPowerSeriesEquiv R M
        (BigWittVector.restrict (TruncationSet.monotone_Ioc h) x)).toMul.val := by
  refine apply_truncatedPowerSeriesEquiv_of_apply_prod
    (AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow Polynomial.X (Nat.succ_le_succ h))).toRingHom x _ ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHomOfDvd_jet (Nat.succ_le_succ h),
    jet_prodOneSubCMulXPow_of_le h, prodOneSubCMulXPow_coeff_restrict]

/-- **Naturality of the finite power-series comparison.** Applying a ring homomorphism `f` to the
coefficients of the image of `x` gives the image of `W(f)(x)`. -/
@[simp] theorem map_truncatedPowerSeriesEquiv {R' : Type*} [CommRing R'] (f : R →+* R') (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    AdjoinRoot.map f (Polynomial.X ^ (N + 1) : R[X]) (Polynomial.X ^ (N + 1)) (by simp)
        (truncatedPowerSeriesEquiv R N x).toMul.val =
      (truncatedPowerSeriesEquiv R' N (BigWittVector.map f x)).toMul.val := by
  refine apply_truncatedPowerSeriesEquiv_of_apply_prod _ x _ ?_
  rw [map_jet, map_prodOneSubCMulXPow, prodOneSubCMulXPow_eq_prod]
  simp [BigWittVector.coeff_map]

/-! ### The infinite comparison -/

private theorem jet_tprodOneSubCMulXPow_coeff_eq_inv (N : ℕ) (x : BigWittVector ⊤ R) :
    jet R (N + 1) (tprodOneSubCMulXPow x.coeff) =
      ↑((truncatedPowerSeriesEquiv R N (BigWittVector.restrict le_top x)).toMul.val⁻¹) := by
  rw [jet_tprodOneSubCMulXPow, truncatedPowerSeriesEquiv_apply_inv, ← jet_prodOneSubCMulXPow,
    prodOneSubCMulXPow_coeff_restrict]

private theorem tprodOneSubCMulXPow_coeff_add (x y : BigWittVector ⊤ R) :
    tprodOneSubCMulXPow (x + y).coeff =
      tprodOneSubCMulXPow x.coeff * tprodOneSubCMulXPow y.coeff :=
  eq_of_forall_jet_succ_eq fun n ↦ by
    rw [map_mul, jet_tprodOneSubCMulXPow_coeff_eq_inv, jet_tprodOneSubCMulXPow_coeff_eq_inv,
      jet_tprodOneSubCMulXPow_coeff_eq_inv, map_add, map_add, toMul_add, Subgroup.coe_mul, mul_inv,
      Units.val_mul]

private theorem tprodOneSubCMulXPow_coeff_injective :
    Function.Injective fun x : BigWittVector ⊤ R ↦ tprodOneSubCMulXPow x.coeff := by
  intro x y h
  refine BigWittVector.ext fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [x.coeff_eq_zero_of_notMem 0 (TruncationSet.zero_notMem _),
      y.coeff_eq_zero_of_notMem 0 (TruncationSet.zero_notMem _)]
  · exact tprodOneSubCMulXPow_eq_iff.mp h n hn

private theorem exists_tprodOneSubCMulXPow_coeff_eq (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    ∃ x : BigWittVector ⊤ R, tprodOneSubCMulXPow x.coeff = f := by
  obtain ⟨a, rfl⟩ := exists_tprodOneSubCMulXPow f hf
  exact ⟨BigWittVector.mk' a, tprodOneSubCMulXPow_eq_iff.mpr fun d hd ↦
    BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_top.mpr hd)⟩

private noncomputable def eulerSeriesUnit (x : BigWittVector ⊤ R) :
    (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R)).ker :=
  ⟨(isUnit_iff_constantCoeff.mpr
      ((constantCoeff_tprodOneSubCMulXPow x.coeff).symm ▸ isUnit_one)).unit, by
    rw [Units.mem_ker_map, MonoidHom.coe_ofClass, IsUnit.unit_spec,
      constantCoeff_tprodOneSubCMulXPow]⟩

private theorem coe_eulerSeriesUnit (x : BigWittVector ⊤ R) :
    ((eulerSeriesUnit x).val : R⟦X⟧) = tprodOneSubCMulXPow x.coeff :=
  IsUnit.unit_spec _

/-- The map `(a_d) ↦ ∏_{d ≥ 1} (1 - a_d X ^ d)⁻¹`, as an additive homomorphism. -/
private noncomputable def eulerSeriesHom :
    BigWittVector ⊤ R →+ Additive (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R)).ker :=
  AddMonoidHom.mk' (fun x ↦ Additive.ofMul (eulerSeriesUnit x)⁻¹) fun x y ↦ by
    rw [← ofMul_mul, ← mul_inv]
    congr 2
    exact Subtype.ext (Units.ext (by
      simp only [Subgroup.coe_mul, Units.val_mul, coe_eulerSeriesUnit,
        tprodOneSubCMulXPow_coeff_add]))

private theorem eulerSeriesHom_bijective : Function.Bijective (eulerSeriesHom (R := R)) := by
  refine ⟨fun x y h ↦ tprodOneSubCMulXPow_coeff_injective ?_, fun u ↦ ?_⟩
  · simp only [eulerSeriesHom, AddMonoidHom.mk'_apply] at h
    simpa only [coe_eulerSeriesUnit] using congrArg (fun z ↦ (z.val.val : R⟦X⟧))
      (inv_injective (Additive.ofMul.injective h))
  obtain ⟨v, hv⟩ : ∃ v, u.toMul⁻¹ = v := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := exists_tprodOneSubCMulXPow_coeff_eq _
    (Units.mem_ker_map.mp v.property)
  refine ⟨x, Additive.toMul.injective (inv_injective (Subtype.ext (Units.ext ?_)))⟩
  simp only [eulerSeriesHom, AddMonoidHom.mk'_apply, toMul_ofMul, inv_inv, coe_eulerSeriesUnit,
    hx, hv]

/-- **The infinite big Witt power-series comparison.** The group isomorphism from the additive
group of big Witt vectors indexed by all positive integers to the multiplicative group of power
series with constant coefficient one, sending `(a_d)` to `∏_{d ≥ 1} (1 - a_d X ^ d)⁻¹`
(Hesselholt, Proposition 1.14): the reciprocal of the image is the infinite Euler product
`PowerSeries.tprodOneSubCMulXPow` of the coordinates (`coe_powerSeriesEquiv_inv`), so its
coefficient of degree `N` is that of the finite product up to `N` (`coeff_powerSeriesEquiv_inv`),
and the reduction modulo `X ^ (N + 1)` is the finite comparison `truncatedPowerSeriesEquiv` of the
restriction to `{1, …, N}` (`jet_powerSeriesEquiv`). -/
noncomputable def powerSeriesEquiv (R : Type*) [CommRing R] :
    BigWittVector ⊤ R ≃+ Additive (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R)).ker :=
  AddEquiv.ofBijective eulerSeriesHom eulerSeriesHom_bijective

-- Not `@[simp]`, so that the simp lemmas below keep the equivalence in their statements.
/-- **The product formula of the infinite comparison.** The reciprocal of the image of `x` is the
infinite Euler product `∏_{d ≥ 1} (1 - x_d X ^ d)`. -/
theorem coe_powerSeriesEquiv_inv (x : BigWittVector ⊤ R) :
    (↑((powerSeriesEquiv R x).toMul.val⁻¹) : R⟦X⟧) = tprodOneSubCMulXPow x.coeff := by
  rw [powerSeriesEquiv, AddEquiv.ofBijective_apply, eulerSeriesHom, AddMonoidHom.mk'_apply,
    toMul_ofMul, Subgroup.coe_inv, inv_inv, coe_eulerSeriesUnit]

/-- The coefficient of degree `n` of the reciprocal of the image of `x` is that of the finite
Euler product `∏_{d = 1}^n (1 - x_d X ^ d)`. -/
@[simp] theorem coeff_powerSeriesEquiv_inv (n : ℕ) (x : BigWittVector ⊤ R) :
    coeff n (↑((powerSeriesEquiv R x).toMul.val⁻¹) : R⟦X⟧) =
      coeff n (prodOneSubCMulXPow n x.coeff) := by
  rw [coe_powerSeriesEquiv_inv, coeff_tprodOneSubCMulXPow]

/-- Modulo `X ^ (N + 1)`, the reciprocal of the image of `x` is the finite Euler product
`∏_{d = 1}^N (1 - x_d X ^ d)`. -/
@[simp] theorem jet_powerSeriesEquiv_inv (N : ℕ) (x : BigWittVector ⊤ R) :
    jet R (N + 1) (↑((powerSeriesEquiv R x).toMul.val⁻¹) : R⟦X⟧) =
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff) := by
  rw [coe_powerSeriesEquiv_inv, jet_tprodOneSubCMulXPow]

/-- **The infinite comparison reduces to the finite ones.** The reduction modulo `X ^ (N + 1)` of
the image of `x` under `powerSeriesEquiv` is the image under `truncatedPowerSeriesEquiv` of the
restriction of `x` to `{1, …, N}`. A power series is determined by these reductions, so they
characterize `powerSeriesEquiv`. -/
@[simp] theorem jet_powerSeriesEquiv (N : ℕ) (x : BigWittVector ⊤ R) :
    jet R (N + 1) ((powerSeriesEquiv R x).toMul.val : R⟦X⟧) =
      ((truncatedPowerSeriesEquiv R N (BigWittVector.restrict le_top x)).toMul.val :
        AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) := by
  refine Units.mul_inv_eq_one.mp ?_
  rw [← jet_tprodOneSubCMulXPow_coeff_eq_inv, ← coe_powerSeriesEquiv_inv, ← map_mul, Units.mul_inv,
    map_one]

/-- The inverse of `powerSeriesEquiv` recovers exactly the coordinates whose finite Euler
products agree with the reciprocal of the given series modulo every power of `X`. -/
theorem powerSeriesEquiv_symm_apply_eq_iff
    {u : Additive (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R)).ker} {x : BigWittVector ⊤ R} :
    (powerSeriesEquiv R).symm u = x ↔ ∀ N, jet R (N + 1) (↑(u.toMul.val⁻¹) : R⟦X⟧) =
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff) := by
  rw [AddEquiv.symm_apply_eq]
  refine ⟨fun h N ↦ by rw [h, jet_powerSeriesEquiv_inv], fun h ↦
    Additive.toMul.injective (Subtype.ext (inv_injective (Units.ext
      (eq_of_forall_jet_succ_eq fun N ↦ by rw [h, jet_powerSeriesEquiv_inv]))))⟩

/-- **Naturality of the infinite power-series comparison.** Applying a ring homomorphism `f` to the
coefficients of the image of `x` gives the image of `W(f)(x)`. -/
@[simp] theorem map_powerSeriesEquiv {R' : Type*} [CommRing R'] (f : R →+* R')
    (x : BigWittVector ⊤ R) :
    PowerSeries.map f ((powerSeriesEquiv R x).toMul.val : R⟦X⟧) =
      (powerSeriesEquiv R' (BigWittVector.map f x)).toMul.val := by
  refine eq_of_forall_jet_succ_eq fun n ↦ ?_
  rw [← map_jet, jet_powerSeriesEquiv, jet_powerSeriesEquiv, map_truncatedPowerSeriesEquiv,
    BigWittVector.map_restrict]

/-- **The power series of a Teichmüller representative.** The Teichmüller representative of `r`
corresponds to `(1 - r X)⁻¹`. -/
@[simp] theorem powerSeriesEquiv_teichmuller_inv (r : R) :
    (↑((powerSeriesEquiv R (BigWittVector.teichmuller _ r)).toMul.val⁻¹) : R⟦X⟧) =
      1 - C r * X := by
  refine eq_of_forall_jet_succ_eq fun n ↦ ?_
  rw [coe_powerSeriesEquiv_inv, jet_tprodOneSubCMulXPow_coeff_eq_inv,
    BigWittVector.restrict_teichmuller, truncatedPowerSeriesEquiv_teichmuller_inv, map_sub, map_one,
    map_mul, jet_C, jet_X]

/-! ### Verschiebung as power substitution -/

open BigWittVector in
private theorem expand_prodOneSubCMulXPow_coeff (N n : ℕ) (hn : n ≠ 0)
    (x : BigWittVector (TruncationSet.Ioc (N / n)) R) :
    expand n hn (prodOneSubCMulXPow (N / n) x.coeff) =
      prodOneSubCMulXPow N
        (verschiebung n (restrict (TruncationSet.Ioc_div N n).le x)).coeff := by
  have himage : (Ioc 0 (N / n)).image (n * ·) = {d ∈ Ioc 0 N | n ∣ d} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_Ioc, Finset.coe_filter,
      TruncationSet.Ioc_div, TruncationSet.coe_Ioc,
      TruncationSet.mem_Ioc, Finset.mem_Ioc] using
        (TruncationSet.Ioc N).image_mul_coe_div n
  rw [map_prodOneSubCMulXPow, prodOneSubCMulXPow_eq_prod]
  -- All factors away from multiples of n are one.
  rw [← prod_filter_of_ne (s := Ioc 0 N) (p := (n ∣ ·)) (by
    intro d _ hd
    by_contra h
    exact hd (by simp [h])), ← himage, prod_image (mul_right_injective₀ hn).injOn]
  refine prod_congr rfl fun d hd ↦ ?_
  have hd' := TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd)
  rw [coeff_verschiebung_mul, coeff_restrict_of_mem _ _ ((TruncationSet.Ioc_div N n).ge hd')]
  simp only [map_sub, map_one, map_mul, expand_C, map_pow, expand_X, pow_mul]

open BigWittVector in
/-- **Verschiebung on truncated series.** Substitution of `X ^ n` through degree `N`
corresponds to `V_n` after restricting the source to degrees through `N / n`.
In particular, a source through degree `L` suffices for target degree `L * n`. -/
@[simp] theorem jetExpand_truncatedPowerSeriesEquiv {L N : ℕ} (n : ℕ) (hn : n ≠ 0)
    (h : N + 1 ≤ n * (L + 1)) (x : BigWittVector (TruncationSet.Ioc L) R) :
    jetExpand (R := R) n hn h (truncatedPowerSeriesEquiv R L x).toMul.val =
      (truncatedPowerSeriesEquiv R N (verschiebung n
        (restrict ((TruncationSet.Ioc_div N n).le.trans (TruncationSet.monotone_Ioc
          (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h)))) x))).toMul.val := by
  have hL : N / n ≤ L := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h)
  have hN := Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hn)
  have he := algHomOfDvd_jetExpand (R := R) n hn h (Nat.succ_le_succ hL) le_rfl hN
    (truncatedPowerSeriesEquiv R L x).toMul.val
  rw [AdjoinRoot.algHomOfDvd_self, AlgHom.id_apply,
    algHomOfDvd_truncatedPowerSeriesEquiv hL] at he
  rw [he, ← restrict_restrict (TruncationSet.Ioc_div N n).le
    (TruncationSet.monotone_Ioc hL)]
  refine apply_truncatedPowerSeriesEquiv_of_apply_prod
    (jetExpand (R := R) n hn hN).toRingHom _ _ ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, jetExpand_jet,
    expand_prodOneSubCMulXPow_coeff N]

/-- **Verschiebung on formal series.** Substitution of `X ^ n` corresponds to `V_n`
on full big Witt vectors. The restriction identifies the full truncation set with
its quotient by `n`. -/
@[simp] theorem expand_powerSeriesEquiv (n : ℕ) (hn : n ≠ 0) (x : BigWittVector ⊤ R) :
    expand n hn ((powerSeriesEquiv R x).toMul.val : R⟦X⟧) =
      (powerSeriesEquiv R (BigWittVector.verschiebung n
        (BigWittVector.restrict (TruncationSet.top_div hn).le x))).toMul.val := by
  refine eq_of_forall_jet_succ_eq fun N ↦ ?_
  rw [← jetExpand_jet n hn (Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hn)),
    jet_powerSeriesEquiv, jet_powerSeriesEquiv, jetExpand_truncatedPowerSeriesEquiv]
  simp only [BigWittVector.restrict_verschiebung, BigWittVector.restrict_restrict]

/-! ### Teichmüller multiplication as rescaling -/

/-- **Multiplication by a Teichmüller representative on formal series.** Multiplication by the
Teichmüller representative of `r` corresponds to the substitution of `r X` for `X`. -/
@[simp] theorem rescale_powerSeriesEquiv (r : R) (x : BigWittVector ⊤ R) :
    rescale r ((powerSeriesEquiv R x).toMul.val : R⟦X⟧) =
      (powerSeriesEquiv R (x * BigWittVector.teichmuller ⊤ r)).toMul.val := by
  have h : rescale r (↑((powerSeriesEquiv R x).toMul.val⁻¹) : R⟦X⟧) =
      ↑((powerSeriesEquiv R (x * BigWittVector.teichmuller ⊤ r)).toMul.val⁻¹) := by
    ext n
    rw [coeff_rescale, coeff_powerSeriesEquiv_inv, coeff_powerSeriesEquiv_inv, ← coeff_rescale,
      map_prodOneSubCMulXPow (rescale r), prodOneSubCMulXPow_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    simp [mul_pow, rescale_X, PowerSeries.rescale_C]
    ring
  refine Units.mul_inv_eq_one.mp ?_
  rw [← h, ← map_mul, Units.mul_inv, map_one]

end TauCeti.BigWitt
