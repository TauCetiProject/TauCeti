/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.PowerSeries
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The characteristic series of a big Witt vector

The characteristic series of a full big Witt vector `x = (x_d)` over a commutative ring `R` is the
power series

`χ(x) = ∏_{d ≥ 1} (1 - x_d X ^ d)`,

the reciprocal of the series attached to `x` by `TauCeti.BigWitt.powerSeriesEquiv`. It identifies
the additive group of `W(R)` with the multiplicative group of power series with constant coefficient
one. In this normalization the Teichmüller representative of `r` has characteristic series
`1 - r X`, and the unit of `W(R)` has characteristic series `1 - X`. It is the convention in which
an endomorphism `f` of a finite projective module corresponds to `det (1 - X f)`, and in which
`W(R)` acts on the `K`-theory of nilpotent endomorphisms.

The ghost components `w_n(x)` are the coefficients of the logarithmic derivative of `χ(x)`:

`-X χ(x)' / χ(x) = ∑_{n ≥ 1} w_n(x) X ^ n`,

over every commutative ring, with no hypothesis on torsion.

## Main definitions

* `TauCeti.BigWittVector.charSeries`: the characteristic series `χ(x)`.

## Main results

* `TauCeti.BigWittVector.charSeries_add`, `TauCeti.BigWittVector.charSeries_injective` and
  `TauCeti.BigWittVector.exists_charSeries_eq_iff`: `χ` turns sums into products, is injective, and
  its values are the power series with constant coefficient one.
* `TauCeti.BigWittVector.charSeries_teichmuller`, `TauCeti.BigWittVector.charSeries_one` and
  `TauCeti.BigWittVector.charSeries_verschiebung`: the values `χ([r]) = 1 - r X` and `χ(1) = 1 - X`,
  and `χ(V_n(x))(X) = χ(x)(X ^ n)`.
* `TauCeti.BigWittVector.X_mul_derivative_charSeries`: the **ghost identity**
  `X χ(x)' = -χ(x) ∑_{n ≥ 1} w_n(x) X ^ n`.
* `TauCeti.BigWittVector.restrict_eq_restrict_iff_coeff_charSeries`: two big Witt vectors have the
  same coordinates up to `N` exactly when their characteristic series agree modulo `X ^ (N + 1)`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, arXiv:1006.3125v3, Proposition 1.14, pp. 14–15,
  for the reciprocal series.
* C. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, in: Algebraic `K`-theory,
  Evanston 1980, Lecture Notes in Mathematics **854**, Springer (1981), 466–493.
-/

public section

open scoped PowerSeries
open Finset PowerSeries

namespace TauCeti.BigWittVector

open BigWitt

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The **characteristic series** `χ(x) = ∏_{d ≥ 1} (1 - x_d X ^ d)` of a full big Witt vector, the
reciprocal of the series attached to `x` by `TauCeti.BigWitt.powerSeriesEquiv`. -/
noncomputable def charSeries (x : BigWittVector ⊤ R) : R⟦X⟧ :=
  ↑((powerSeriesEquiv R x).toMul.val⁻¹)

/-- The characteristic series is the infinite Euler product `∏_{d ≥ 1} (1 - x_d X ^ d)`. -/
theorem charSeries_eq_tprodOneSubCMulXPow (x : BigWittVector ⊤ R) :
    charSeries x = tprodOneSubCMulXPow x.coeff :=
  coe_powerSeriesEquiv_inv x

/-- The characteristic series is a unit. -/
theorem isUnit_charSeries (x : BigWittVector ⊤ R) : IsUnit (charSeries x) :=
  Units.isUnit _

/-- The characteristic series has constant coefficient one. -/
@[simp]
theorem constantCoeff_charSeries (x : BigWittVector ⊤ R) : constantCoeff (charSeries x) = 1 := by
  rw [charSeries_eq_tprodOneSubCMulXPow, constantCoeff_tprodOneSubCMulXPow]

/-! ### The group law -/

/-- The characteristic series of zero is `1`. -/
@[simp]
theorem charSeries_zero : charSeries (0 : BigWittVector ⊤ R) = 1 := by
  simp [charSeries]

/-- The characteristic series turns sums of big Witt vectors into products. -/
@[simp]
theorem charSeries_add (x y : BigWittVector ⊤ R) :
    charSeries (x + y) = charSeries x * charSeries y := by
  rw [charSeries, map_add, toMul_add, Subgroup.coe_mul, mul_inv, Units.val_mul, charSeries,
    charSeries]

/-- The characteristic series of `-x` is the series attached to `x` by
`TauCeti.BigWitt.powerSeriesEquiv`. -/
theorem charSeries_neg (x : BigWittVector ⊤ R) :
    charSeries (-x) = ((powerSeriesEquiv R x).toMul.val : R⟦X⟧) := by
  simp [charSeries]

/-- The characteristic series of `-x` is inverse to that of `x`. -/
@[simp]
theorem charSeries_mul_charSeries_neg (x : BigWittVector ⊤ R) :
    charSeries x * charSeries (-x) = 1 := by
  rw [← charSeries_add, add_neg_cancel, charSeries_zero]

/-- The characteristic series turns multiples of a big Witt vector into powers. -/
theorem charSeries_nsmul (n : ℕ) (x : BigWittVector ⊤ R) :
    charSeries (n • x) = charSeries x ^ n := by
  induction n with
  | zero => rw [zero_nsmul, charSeries_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, charSeries_add, ih, pow_succ]

/-- A big Witt vector is determined by its characteristic series. -/
theorem charSeries_injective : Function.Injective (charSeries : BigWittVector ⊤ R → R⟦X⟧) :=
  fun _ _ h ↦ (powerSeriesEquiv R).injective <| Additive.toMul.injective <| Subtype.ext <|
    inv_injective <| Units.ext h

/-- Two big Witt vectors are equal exactly when their characteristic series are. -/
@[simp]
theorem charSeries_inj {x y : BigWittVector ⊤ R} : charSeries x = charSeries y ↔ x = y :=
  charSeries_injective.eq_iff

/-- The characteristic series of big Witt vectors are the power series with constant coefficient
one. -/
theorem exists_charSeries_eq_iff {f : R⟦X⟧} :
    (∃ x : BigWittVector ⊤ R, charSeries x = f) ↔ constantCoeff f = 1 := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ constantCoeff_charSeries x, fun hf ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_tprodOneSubCMulXPow f hf
  exact ⟨mk' a, (charSeries_eq_tprodOneSubCMulXPow _).trans <| tprodOneSubCMulXPow_eq_iff.2
    fun d hd ↦ coeff_mk'_of_mem _ (TruncationSet.mem_top.2 hd)⟩

/-! ### Teichmüller representatives, Verschiebung and coefficient maps -/

/-- The characteristic series of the Teichmüller representative of `r` is `1 - r X`. -/
@[simp]
theorem charSeries_teichmuller (r : R) : charSeries (teichmuller ⊤ r) = 1 - C r * X :=
  powerSeriesEquiv_teichmuller_inv r

/-- The characteristic series of the unit of `W(R)` is `1 - X`. -/
@[simp]
theorem charSeries_one : charSeries (1 : BigWittVector ⊤ R) = 1 - X := by
  rw [← map_one (teichmuller ⊤), charSeries_teichmuller, map_one, one_mul]

/-- **Verschiebung is a substitution**: `χ(V_n(x))(X) = χ(x)(X ^ n)`. The restriction identifies the
full truncation set with its quotient by `n`. -/
@[simp]
theorem charSeries_verschiebung (n : ℕ) (hn : n ≠ 0) (x : BigWittVector ⊤ R) :
    charSeries (verschiebung n (restrict (TruncationSet.top_div hn).le x)) =
      expand n hn (charSeries x) := by
  rw [← neg_neg x, map_neg, map_neg, charSeries_neg, charSeries_neg, expand_powerSeriesEquiv]

/-- The characteristic series is natural in the coefficient ring. -/
@[simp]
theorem map_charSeries (f : R →+* R') (x : BigWittVector ⊤ R) :
    PowerSeries.map f (charSeries x) = charSeries (map f x) := by
  obtain ⟨y, rfl⟩ := neg_surjective x
  rw [charSeries_neg, map_powerSeriesEquiv, map_neg, charSeries_neg]

/-! ### The ghost identity -/

/-- **The ghost identity.** The ghost components of `x` are the coefficients of the logarithmic
derivative of its characteristic series: `-X χ(x)' = χ(x) ∑_{n ≥ 1} w_n(x) X ^ n`, over every
commutative ring. The ghost polynomial of index `0` is zero. -/
theorem X_mul_derivative_charSeries (x : BigWittVector ⊤ R) :
    X * d⁄dX (charSeries x) =
      -(charSeries x * PowerSeries.mk fun n ↦ ghostPolynomial n x.coeff) := by
  ext n
  -- in degree `n`, both sides only see the finite Euler product up to `n`
  have h := X_pow_dvd_iff.1 (X_pow_dvd_X_mul_derivative_prodOneSubCMulXPow_add_mul n x.coeff) n
    n.lt_succ_self
  rw [map_add, coeff_X_mul_derivative, ← coeff_tprodOneSubCMulXPow,
    ← charSeries_eq_tprodOneSubCMulXPow, ← coeff_X_mul_derivative] at h
  rw [eq_neg_of_add_eq_zero_left h, map_neg, neg_inj]
  refine jet_eq_jet_iff.1 ?_ n n.lt_succ_self
  rw [map_mul, map_mul, charSeries_eq_tprodOneSubCMulXPow, jet_tprodOneSubCMulXPow]
  congr 1
  refine jet_eq_jet_iff.2 fun k hk ↦ ?_
  simp only [map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_Ioc, coeff_mk]
  split_ifs with h0
  · rfl
  · rw [show k = 0 by lia, ghostPolynomial_zero]

/-! ### Truncation -/

/-- **Truncation in terms of characteristic series.** Two big Witt vectors have the same restriction
to `{1, …, N}` exactly when their characteristic series agree modulo `X ^ (N + 1)`. -/
theorem restrict_eq_restrict_iff_coeff_charSeries {N : ℕ} {x y : BigWittVector ⊤ R} :
    restrict (le_top : TruncationSet.Ioc N ≤ ⊤) x = restrict le_top y ↔
      ∀ n ≤ N, PowerSeries.coeff n (charSeries x) = PowerSeries.coeff n (charSeries y) := by
  simp_rw [charSeries_eq_tprodOneSubCMulXPow, ← Nat.lt_succ_iff]
  rw [← jet_eq_jet_iff, jet_tprodOneSubCMulXPow, jet_tprodOneSubCMulXPow,
    jet_prodOneSubCMulXPow_eq_jet_iff]
  refine ⟨fun h n hn hN ↦ ?_, fun h ↦ ext fun n ↦ ?_⟩
  · have hmem := TruncationSet.mem_Ioc.2 ⟨hn, hN⟩
    simpa [coeff_restrict_of_mem _ _ hmem] using congrArg (fun z ↦ z.coeff n) h
  · by_cases hn : n ∈ TruncationSet.Ioc N
    · rw [coeff_restrict_of_mem _ _ hn, coeff_restrict_of_mem _ _ hn]
      exact h n (TruncationSet.mem_Ioc.1 hn).1 (TruncationSet.mem_Ioc.1 hn).2
    · rw [coeff_eq_zero_of_notMem _ _ hn, coeff_eq_zero_of_notMem _ _ hn]

end TauCeti.BigWittVector
