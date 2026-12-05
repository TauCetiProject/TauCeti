/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Polynomials as power series

`MvPolynomial.coe_finsuppProd_pow` moves a finitely supported product of polynomial powers
through the coercion to multivariate power series. It lets coefficient computations for such
products use the polynomial API, for example when substituting polynomials into power series.
`MvPolynomial.constantCoeff_coe` identifies the constant coefficient before and after coercion
using Mathlib's `MvPolynomial.coeff_coe`.
The coefficient semiring need only be commutative; no norm or topology is required.

`MvPowerSeries.isScalarTower_right` records that coefficientwise left scalar multiplication on
`MvPowerSeries σ A` forms a scalar tower with power-series multiplication, `MvPowerSeries.X_ne_zero`
records that every coordinate variable `X s` is nonzero over a nontrivial semiring,
`MvPowerSeries.coeff_X_add_X_pow` is the binomial formula for the coefficients of `(X + Y) ^ n` in
`R⟦X, Y⟧` (the power-series counterpart of `MvPolynomial.coeff_add_pow`, over any semiring),
`MvPowerSeries.coeff_single_add_single_eq_zero` reads off the vanishing of the coefficients of a
two-variable series supported in a box `[0, N) × [0, N)`,
`MvPowerSeries.coeff_single_add_single_X_left`, `coeff_single_add_single_X_right` and
`coeff_single_add_single_X_mul_X` read off the coefficients of `X i`, `X j` and `X i * X j` at
`X_i^a X_j^b` for distinct `i ≠ j`, `MvPowerSeries.apply_le_one_of_coeff_X_ne_zero` bounds the
exponents in the support of `X i` by `1`, and
`MvPowerSeries.mem_support` bridges `Function.support` with `MvPowerSeries.coeff`, while
`support_zero`, `support_add`, `support_smul_subset`, `support_neg`, and `support_sub` relate the
support to the additive operations and scalar multiplication, for any additive coefficients and
any scalar semiring;
`MvPowerSeries.constantCoeff_eq_zero_of_degree_ne_zero` detects a vanishing constant coefficient.
`MvPowerSeries.coeff_map_mul_mem` shows that left
multiplication by a scalar power series preserves membership of coefficients in a submodule.
The instances `MvPowerSeries.instCharP` and `MvPowerSeries.instExpChar` give `R⟦X_σ⟧` the
characteristic and the exponential characteristic of `R`, since the constants embed.
-/

public section

namespace MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

/-- The constant coefficient of a polynomial viewed as a power series is its constant
coefficient as a polynomial. -/
@[simp]
theorem constantCoeff_coe (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries σ R) = constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, constantCoeff_eq]

/-- The coercion of polynomials to power series commutes with products of powers. -/
@[simp, norm_cast]
theorem coe_finsuppProd_pow (a : σ → MvPolynomial τ R) (d : σ →₀ ℕ) :
    ((d.prod fun s n ↦ a s ^ n : MvPolynomial τ R) : MvPowerSeries τ R) =
      d.prod fun s n ↦ (a s : MvPowerSeries τ R) ^ n := by
  simpa only [map_pow, coeToMvPowerSeries.ringHom_apply] using
    map_finsuppProd (coeToMvPowerSeries.ringHom (σ := τ) (R := R)) d (fun s n ↦ a s ^ n)

end MvPolynomial

namespace MvPowerSeries

variable {R : Type*} [Semiring R]

/-- Left scalar multiplication by `R` on `MvPowerSeries σ A` forms a scalar tower with
multiplication in `MvPowerSeries σ A`. -/
instance isScalarTower_right {σ A : Type*} [Semiring A] [Module R A] [IsScalarTower R A A] :
    IsScalarTower R (MvPowerSeries σ A) (MvPowerSeries σ A) where
  smul_assoc r f g := by
    classical
    ext n
    simp [(coeff _).map_smul_of_tower r, coeff_mul, Finset.smul_sum, smul_mul_assoc]

/-- Power series over a semiring of characteristic `p` have characteristic `p`, since the
constants embed. -/
instance instCharP {σ : Type*} (p : ℕ) [CharP R p] : CharP (MvPowerSeries σ R) p :=
  charP_of_injective_ringHom C_injective p

/-- Power series over a semiring of exponential characteristic `p` have exponential
characteristic `p`, since the constants embed. -/
instance instExpChar {σ : Type*} (p : ℕ) [ExpChar R p] : ExpChar (MvPowerSeries σ R) p :=
  expChar_of_injective_ringHom C_injective p

/-- Over a nontrivial semiring, every coordinate indeterminate `X s` is nonzero. -/
@[simp]
theorem X_ne_zero {σ : Type*} [Nontrivial R] (s : σ) : (X s : MvPowerSeries σ R) ≠ 0 := fun h ↦ by
  classical
  have h1 := congrArg (coeff (Finsupp.single s 1)) h
  rw [coeff_X, ite_eq_left rfl, map_zero] at h1
  exact one_ne_zero h1

/-- The coefficient of `X^(d 0) Y^(d 1)` in `(X + Y) ^ n` is `n.choose (d 0)` if
`d 0 + d 1 = n`, and `0` otherwise. -/
theorem coeff_X_add_X_pow (d : Fin 2 →₀ ℕ) (n : ℕ) :
    coeff d ((X 0 + X 1 : MvPowerSeries (Fin 2) R) ^ n) =
      if d 0 + d 1 = n then (n.choose (d 0) : R) else 0 := by
  -- Over `ℕ` this is `MvPolynomial.coeff_add_pow`; it maps to any semiring.
  have hnat : coeff d ((X 0 + X 1 : MvPowerSeries (Fin 2) ℕ) ^ n) =
      if d 0 + d 1 = n then n.choose (d 0) else 0 := by
    simpa [← MvPolynomial.coeff_coe] using MvPolynomial.coeff_add_pow (R := ℕ) d n
  simpa only [← coeff_map, map_pow, map_add, map_X, Nat.coe_castRingHom, apply_ite,
    Nat.cast_zero] using congrArg (Nat.castRingHom R) hnat

/-- If the coefficients of a two-variable power series vanish outside the box `[0, N) × [0, N)`,
then its coefficient at `X₀^i X₁^j` vanishes once `i` or `j` reaches `N`. -/
theorem coeff_single_add_single_eq_zero {f : MvPowerSeries (Fin 2) R} {N : ℕ}
    (hf : ∀ ν, coeff ν f ≠ 0 → ν 0 < N ∧ ν 1 < N) {i j : ℕ} (h : N ≤ i ∨ N ≤ j) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j) f = 0 := by
  by_contra hne
  have := hf _ hne
  simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq,
    Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
    Fin.one_eq_zero_iff, zero_add] at this
  omega

section CoeffX

variable {σ : Type*} {i j : σ}

/-- For distinct variables `i ≠ j`, the coefficient of `X i` at `X_i^a X_j^b` is `1` exactly when
`a = 1` and `b = 0`. -/
theorem coeff_single_add_single_X_left (hij : i ≠ j) (a b : ℕ) :
    coeff (Finsupp.single i a + Finsupp.single j b) (X i : MvPowerSeries σ R) =
      if a = 1 ∧ b = 0 then 1 else 0 := by
  classical
  rw [coeff_X]
  refine if_congr ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩ rfl rfl
  have hi := congr($h i)
  have hj := congr($h j)
  simp [hij, hij.symm] at hi hj
  omega

/-- For distinct variables `i ≠ j`, the coefficient of `X j` at `X_i^a X_j^b` is `1` exactly when
`a = 0` and `b = 1`. -/
theorem coeff_single_add_single_X_right (hij : i ≠ j) (a b : ℕ) :
    coeff (Finsupp.single i a + Finsupp.single j b) (X j : MvPowerSeries σ R) =
      if a = 0 ∧ b = 1 then 1 else 0 := by
  rw [add_comm, coeff_single_add_single_X_left hij.symm]
  exact if_congr and_comm rfl rfl

/-- For distinct variables `i ≠ j`, the coefficient of `X i * X j` at `X_i^a X_j^b` is `1` exactly
when `a = b = 1`. -/
theorem coeff_single_add_single_X_mul_X (hij : i ≠ j) (a b : ℕ) :
    coeff (Finsupp.single i a + Finsupp.single j b) (X i * X j : MvPowerSeries σ R) =
      if a = 1 ∧ b = 1 then 1 else 0 := by
  classical
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, one_mul]
  refine if_congr ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩ rfl rfl
  have hi := congr($h i)
  have hj := congr($h j)
  simp [hij, hij.symm] at hi hj
  omega

/-- Every exponent at which `X i` has a nonzero coefficient is at most `1` in each variable. -/
theorem apply_le_one_of_coeff_X_ne_zero {μ : σ →₀ ℕ} (hμ : coeff μ (X i : MvPowerSeries σ R) ≠ 0)
    (k : σ) : μ k ≤ 1 := by
  classical
  rw [coeff_X] at hμ
  split_ifs at hμ with h
  · rw [h, Finsupp.single_apply]
    split_ifs <;> omega
  · exact absurd rfl hμ

end CoeffX

/-- An exponent `α` belongs to `f.support` if and only if `coeff α f ≠ 0`. -/
theorem mem_support {σ : Type*} {f : MvPowerSeries σ R} {α : σ →₀ ℕ} :
    α ∈ f.support ↔ coeff α f ≠ 0 := by
  simp only [coeff_apply]
  exact Function.mem_support

/-- A series supported in nonzero total degrees has zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_degree_ne_zero {σ : Type*} (f : MvPowerSeries σ R)
    (hf : ∀ d ∈ f.support, d.degree ≠ 0) : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← not_not (a := coeff 0 f = 0)]
  exact fun h ↦ hf 0 (mem_support.mpr h) ((Finsupp.degree_eq_zero_iff _).mpr rfl)

/-- The zero power series has empty support. -/
@[simp]
theorem support_zero {σ M : Type*} [Zero M] : (0 : MvPowerSeries σ M).support = ∅ :=
  Function.support_zero

/-- The support of a sum of power series is contained in the union of their supports. -/
theorem support_add {σ M : Type*} [AddMonoid M] (f g : MvPowerSeries σ M) :
    (f + g).support ⊆ f.support ∪ g.support :=
  Function.support_add f g

/-- Scalar multiplication shrinks the support of a power series. -/
theorem support_smul_subset {σ S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] (c : S)
    (f : MvPowerSeries σ M) : (c • f).support ⊆ f.support :=
  Function.support_const_smul_subset c f

/-- Negation preserves the support of a power series. -/
@[simp]
theorem support_neg {σ M : Type*} [AddGroup M] (f : MvPowerSeries σ M) :
    (-f).support = f.support :=
  Function.support_neg f

/-- The support of a difference of power series is contained in the union of their supports. -/
theorem support_sub {σ M : Type*} [AddGroup M] (f g : MvPowerSeries σ M) :
    (f - g).support ⊆ f.support ∪ g.support :=
  Function.support_sub f g

/-- Left multiplication by a scalar power series `MvPowerSeries.map (algebraMap R A) D` preserves
membership of all coefficients in an `R`-submodule `E` of `A`. -/
theorem coeff_map_mul_mem {σ R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (D : MvPowerSeries σ R) {U : MvPowerSeries σ A} {E : Submodule R A}
    (hU : ∀ α, coeff α U ∈ E) (β : σ →₀ ℕ) :
    coeff β (MvPowerSeries.map (algebraMap R A) D * U) ∈ E := by
  classical
  rw [coeff_mul]
  refine E.sum_mem fun uv _ ↦ ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact E.smul_mem _ (hU uv.2)

end MvPowerSeries
