/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs

import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The functional equation of the exponential for substituted series

For substitutable series `a` and `b` (nilpotent constant terms) in any number of variables over a
`ℚ`-algebra, `exp (a + b) = exp a * exp b`, where `exp g` is the substitution
`(PowerSeries.exp A).subst g`.
The universal case `exp (X₀ + X₁) = exp X₀ * exp X₁` in two variables is the identity
`(m + n).choose m / (m + n)! = 1 / m! * 1 / n!` between coefficients; substituting `a` and `b` for
`X₀` and `X₁` gives the general case.

## Main declarations

* `PowerSeries.subst_exp_add`: `exp (a + b) = exp a * exp b`.
* `TauCeti.subst_exp_sum` and `TauCeti.subst_exp_nsmul`: finite sums and natural multiples of
  substitutable exponents. The power law uses Mathlib's `PowerSeries.exp_pow_eq_rescale_exp`.
* `MvPowerSeries.rescale_mul_prod_pow_eq_mul_subst_exp`: rescaled factorizations multiply by
  summing the substitutable exponents with their multiplicities.
* `PowerSeries.rescale_subst_eq_mul_subst_exp_of_rescale_eq`: pull a rescaled factorization with
  a substitutable exponent back along a linear series, using
  `PowerSeries.subst_rescale_of_degree_eq_one`.
* `PowerSeries.subst_exp_algebraMap`: substituted into a series over an algebra `S` over `A`, the
  exponential over `A` is the exponential over `S`.
* `PowerSeries.constantCoeff_subst_exp`: `exp g` has constant coefficient one when `g` has none.
* `PowerSeries.HasSubst.coeff_le_coeff_subst_exp` and
  `PowerSeries.HasSubst.coeff_subst_exp_nonneg` give `0 ≤ [Xᵏ] g ≤ [Xᵏ] exp g` for a substitutable
  series `g` with nonnegative coefficients through degree `k` in a preordered commutative
  `ℚ`-algebra. We assume `0 ≤ 1` and that addition, multiplication by nonnegative elements
  and scaling by nonnegative rationals preserve the order.
* `MvPowerSeries.pderiv_subst_exp`: the multivariate chain rule `∂ᵢ (exp g) = ∂ᵢ g · exp g`.
* `PowerSeries.derivative_subst_exp` and `PowerSeries.eq_subst_exp_of_derivative_eq_mul`: the
  chain rule `(exp g)′ = g′ exp g`, and its converse: a series `f` with constant coefficient one
  and `f′ = g′ f` is `exp g`. Here the coefficients of `g` lie in any algebra over the
  `ℚ`-algebra `A`, which need not itself carry a `ℚ`-algebra structure; this is how the
  exponential formulas for generating functions over a ring of symmetric functions are stated.
* `Derivation.mapCoeffsPowerSeries_subst_exp`: the coefficientwise chain rule
  `D (exp g) = D g * exp g` for a series `g` with zero constant coefficient.

## Provenance

Adapted from `New.expSubst_add` in `src/Lib/General/Algebra/IntegralPowerSeries.lean` of the Lean
proof of the Riemann hypothesis by Levent Alpöge with Claude, as published under Apache 2.0 at
https://github.com/leanprover-community/riemann-hypothesis (commit `3ad0b4b58709`), where the
coefficients are in `ℂ_[p]` and the series have no constant term. Here the coefficients are in any
commutative `ℚ`-algebra and the constant terms need only be nilpotent.
-/

public section

namespace PowerSeries

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- Substituted into a multivariate series over an algebra, the exponential may be
computed after mapping its coefficients to that algebra. -/
theorem subst_exp_algebraMap {S : Type*} [CommRing S] [Algebra A S] [Algebra ℚ S]
    {g : MvPowerSeries σ S} (hg : HasSubst g) :
    (exp A).subst g = (exp S).subst g := by
  have hm : (exp A).subst g = (PowerSeries.map (algebraMap A S) (exp A)).subst g := by
    rw [← PowerSeries.coe_substAlgHom hg]
    exact MvPowerSeries.substAlgHom_apply_eq_subst_map hg.const (exp A)
  rw [hm, map_exp]

/-- **The functional equation of the exponential.** For multivariate series `a` and `b` that can
be substituted (their constant terms are nilpotent), `exp (a + b) = exp a * exp b`. -/
theorem subst_exp_add {S : Type*} [CommRing S] [Algebra A S]
    {a b : MvPowerSeries σ S} (ha : HasSubst a) (hb : HasSubst b) :
    (exp A).subst (a + b) = (exp A).subst a * (exp A).subst b := by
  let : Algebra ℚ S := ((algebraMap A S).comp (algebraMap ℚ A)).toAlgebra
  rw [subst_exp_algebraMap ((HasSubst.ideal (S := S)).add_mem ha hb),
    subst_exp_algebraMap ha, subst_exp_algebraMap hb]
  -- The universal case in two variables, compared coefficient by coefficient.
  have h_univ : (exp S).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) S) =
      (exp S).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) S) *
        (exp S).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) S) := by
    ext e
    rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
    simp only [coeff_exp, ← map_natCast (algebraMap ℚ S), ← map_mul]
    congr 1
    rw [Nat.cast_add_choose ℚ]
    field_simp
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s; exacts [ha, hb]
  -- Substituting `a` for `X₀` and `b` for `X₁` commutes with the exponential.
  have h_comm (F : MvPowerSeries (Fin 2) S) (hF : MvPowerSeries.constantCoeff F = 0) :
      ((exp S).subst F).subst ![a, b] = (exp S).subst (F.subst ![a, b]) :=
    MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hF).const hab _
  simpa [MvPowerSeries.subst_add hab, MvPowerSeries.subst_mul hab, h_comm,
    MvPowerSeries.subst_X hab] using congrArg (MvPowerSeries.subst ![a, b]) h_univ

end PowerSeries

namespace TauCeti

open PowerSeries

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponential of a finite sum of substitutable series is the product of their
exponentials. -/
theorem subst_exp_sum {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ A}
    (hf : ∀ i ∈ s, HasSubst (f i)) :
    (exp A).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp A).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [subst_zero_eq_C_constantCoeff]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have hsum : HasSubst (∑ j ∈ s, f j) := (HasSubst.ideal (S := A)).sum_mem hfs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, subst_exp_add hfi hsum, ih hfs]

/-- The exponential of a natural multiple of a substitutable series is the corresponding
power of its exponential. -/
theorem subst_exp_nsmul {S : Type*} [CommRing S] [Algebra A S] {E : MvPowerSeries σ S}
    (hE : HasSubst E) (n : ℕ) :
    (exp A).subst (n • E) = ((exp A).subst E) ^ n := by
  let : Algebra ℚ S := ((algebraMap A S).comp (algebraMap ℚ A)).toAlgebra
  have hn : HasSubst (n • E) := by
    simpa only [Nat.cast_smul_eq_nsmul] using hE.smul' (n : S)
  rw [subst_exp_algebraMap hn, subst_exp_algebraMap hE]
  symm
  calc
    ((exp S).subst E) ^ n = ((exp S ^ n).subst E) := (subst_pow hE _ n).symm
    _ = ((exp S).rescale (n : S)).subst E :=
      congrArg (subst E) (exp_pow_eq_rescale_exp n)
    _ = (exp S).subst (n • E) := by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' (n : S)) hE, subst_smul hE]
      simp only [subst_X hE, Nat.cast_smul_eq_nsmul]

end TauCeti

namespace MvPowerSeries

open PowerSeries (exp)

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- **The chain rule for the exponential in several variables**: `∂ᵢ (exp g) = ∂ᵢ g · exp g` for
a substitutable series `g` with coefficients in an algebra `S` over the `ℚ`-algebra `A`. -/
theorem pderiv_subst_exp {S : Type*} [CommRing S] [Algebra A S] {g : MvPowerSeries σ S}
    (hg : PowerSeries.HasSubst g) (i : σ) :
    pderiv i ((exp A).subst g) = pderiv i g * (exp A).subst g := by
  have h : (exp A).subst g = (PowerSeries.map (algebraMap A S) (exp A)).subst g := by
    rw [← PowerSeries.coe_substAlgHom hg]
    exact substAlgHom_apply_eq_subst_map hg.const (exp A)
  rw [h, PowerSeries.pderiv_subst hg, PowerSeries.derivative_map, PowerSeries.derivative_exp,
    mul_comm]

/-- Given rescaled factorizations with substitutable exponents, rescaling a product of their
powers multiplies the prefactors and exponentiates the multiplicity-weighted sum. The
additional multiplier `H` contributes its rescaling to the prefactor. -/
theorem rescale_mul_prod_pow_eq_mul_subst_exp (H : MvPowerSeries σ A)
    {ι : Type*} {s : Finset ι} {m : ι → ℕ} {a : σ → A} {F W E : ι → MvPowerSeries σ A}
    (hE : ∀ i ∈ s, PowerSeries.HasSubst (E i))
    (hF : ∀ i ∈ s, (F i).rescale a = W i * (exp A).subst (E i)) :
    (H * ∏ i ∈ s, F i ^ m i).rescale a =
      (H.rescale a * ∏ i ∈ s, W i ^ m i) * (exp A).subst (∑ i ∈ s, m i • E i) := by
  have hsum : (exp A).subst (∑ i ∈ s, m i • E i) =
      ∏ i ∈ s, ((exp A).subst (E i)) ^ m i := by
    rw [TauCeti.subst_exp_sum]
    · exact Finset.prod_congr rfl fun i hi ↦ TauCeti.subst_exp_nsmul (hE i hi) (m i)
    · intro i hi
      rw [← Nat.cast_smul_eq_nsmul A]
      exact (hE i hi).smul' _
  calc
    (H * ∏ i ∈ s, F i ^ m i).rescale a =
        H.rescale a * ∏ i ∈ s, ((F i).rescale a) ^ m i := by
      simp only [map_mul, map_prod, map_pow]
    _ = H.rescale a * ∏ i ∈ s, W i ^ m i * ((exp A).subst (E i)) ^ m i := by
      exact congrArg (H.rescale a * ·) (Finset.prod_congr rfl fun i hi ↦ by
        simp only [hF i hi, mul_pow])
    _ = _ := by simp only [Finset.prod_mul_distrib, hsum, mul_assoc]

end MvPowerSeries

namespace PowerSeries

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- Substituting a degree-one series into a rescaled factorization with substitutable
exponent `E` pulls back both the prefactor and the exponent. -/
theorem rescale_subst_eq_mul_subst_exp_of_rescale_eq (F : PowerSeries A)
    {W E : PowerSeries A} {a : A} {L : MvPowerSeries σ A}
    (hL : ∀ d ∈ Function.support L, d.degree = 1) (hE : HasSubst E)
    (hF : F.rescale a = W * (exp A).subst E) :
    (F.subst L).rescale (Function.const σ a) =
      W.subst L * (exp A).subst (E.subst L) := by
  have hLs : HasSubst L := .of_constantCoeff_zero
    (L.constantCoeff_eq_zero_of_degree_ne_zero fun d hd ↦ by simp [hL d hd])
  rw [← subst_rescale_of_degree_eq_one a L hL, hF, subst_mul hLs, subst_comp_subst_apply hE hLs]

/-! ### The exponential as the solution of `f′ = g′ f` -/

section Derivative

variable {S : Type*} [CommRing S] [Algebra A S]

/-- The exponential of a power series without constant term has constant coefficient one. The
coefficients lie in any algebra `S` over the `ℚ`-algebra `A`. -/
@[simp]
theorem constantCoeff_subst_exp {g : S⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff ((exp A).subst g) = 1 := by
  rw [constantCoeff_subst_of_constantCoeff_zero' hg, constantCoeff_exp, map_one]

/-- **The chain rule for the exponential**: `(exp g)′ = g′ exp g` for a substitutable series `g`
with coefficients in an algebra `S` over the `ℚ`-algebra `A`. -/
theorem derivative_subst_exp {g : S⟦X⟧} (hg : HasSubst g) :
    d⁄dX ((exp A).subst g) = d⁄dX g * (exp A).subst g := by
  rw [← subst_map_algebraMap hg, derivative_subst hg, derivative_map, derivative_exp, mul_comm]

/-- **The exponential is the solution of `f′ = g′ f`**: a power series `f` with constant
coefficient one whose derivative is `g′ f`, for a series `g` without constant term, is `exp g`.
The coefficients lie in any algebra `S` over the `ℚ`-algebra `A`. -/
theorem eq_subst_exp_of_derivative_eq_mul {f g : S⟦X⟧} (hg : constantCoeff g = 0)
    (hf : constantCoeff f = 1) (h : d⁄dX f = d⁄dX g * f) : f = (exp A).subst g := by
  let : Module ℚ S := Module.compHom S (algebraMap ℚ A)
  have : HasUniqueDiv S := .of_module_rat S
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  refine eq_of_mul_derivative_eq_mul (u := 1) (w := d⁄dX g) (by rw [map_one]; exact one_mem _)
    (by rw [hf, constantCoeff_subst_exp hg]) (by rw [one_mul, h])
    (by rw [one_mul, derivative_subst_exp hsub])

/-- For `g` with zero constant coefficient, applying `D` coefficientwise gives
`D (exp g) = D g * exp g`, where `exp g` is `(exp A).subst g`. The coefficients
of `g` lie in any algebra `S` over the `ℚ`-algebra `A`. -/
theorem _root_.Derivation.mapCoeffsPowerSeries_subst_exp {R : Type*} [CommSemiring R] [Algebra R S]
    (D : Derivation R S S) {g : S⟦X⟧} (hg : constantCoeff g = 0) :
    D.mapCoeffsPowerSeries ((exp A).subst g) =
      D.mapCoeffsPowerSeries g * (exp A).subst g := by
  let : Module ℚ S :=
    Module.compHom S ((algebraMap A S).comp (algebraMap ℚ A))
  let : HasUniqueDiv S := .of_module_rat _
  let q := D.mapCoeffsPowerSeries ((exp A).subst g) -
    D.mapCoeffsPowerSeries g * (exp A).subst g
  have hDE : derivative (D.mapCoeffsPowerSeries ((exp A).subst g)) =
      D.mapCoeffsPowerSeries (derivative g) * (exp A).subst g +
        derivative g * D.mapCoeffsPowerSeries ((exp A).subst g) := by
    rw [← Derivation.mapCoeffsPowerSeries_derivative,
      derivative_subst_exp (HasSubst.of_constantCoeff_zero' hg),
      Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hq : derivative q = derivative g * q := by
    dsimp only [q]
    rw [map_sub, hDE, Derivation.leibniz, derivative_subst_exp (HasSubst.of_constantCoeff_zero' hg),
      ← Derivation.mapCoeffsPowerSeries_derivative]
    simp only [smul_eq_mul]
    ring
  have hq0 : constantCoeff q = 0 := by
    simp [q, Derivation.constantCoeff_mapCoeffsPowerSeries,
      hg, constantCoeff_subst_exp hg]
  have hz : q = 0 := eq_of_mul_derivative_eq_mul (u := 1)
    (by rw [map_one]; exact one_mem _) (by simpa using hq0)
    (by rw [one_mul]; exact hq) (by simp)
  exact sub_eq_zero.mp hz



end Derivative

section Ordered

variable [Preorder A] [IsOrderedAddMonoid A] [ZeroLEOneClass A] [PosMulMono A] [PosSMulMono ℚ A]

/-- If a substitutable series `g` has nonnegative coefficients through degree `k`, the
linear term of the exponential gives the lower bound `[Xᵏ] g ≤ [Xᵏ] exp g`. -/
theorem HasSubst.coeff_le_coeff_subst_exp {g : A⟦X⟧} (hg : HasSubst g)
    (k : ℕ) (h : ∀ n ≤ k, 0 ≤ coeff n g) :
    coeff k g ≤ coeff k ((exp A).subst g) := by
  rw [coeff_subst' hg]
  refine le_trans ?_ (single_le_finsum 1 (coeff_subst_finite' hg (exp A) k) fun n ↦ ?_)
  · simp
  · rw [coeff_exp, algebraMap_smul]
    exact smul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (coeff_pow_nonneg _ k h)

/-- If a substitutable series `g` has nonnegative coefficients through degree `k`, the
coefficient of degree `k` in `exp g` is nonnegative. -/
theorem HasSubst.coeff_subst_exp_nonneg {g : A⟦X⟧} (hg : HasSubst g)
    (k : ℕ) (h : ∀ n ≤ k, 0 ≤ coeff n g) :
    0 ≤ coeff k ((exp A).subst g) :=
  (h k le_rfl).trans (hg.coeff_le_coeff_subst_exp k h)

end Ordered

end PowerSeries
