/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Hadamard products and diagonals of power series

The *Hadamard product* of `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ` is the coefficientwise product
`hadamard f g = ∑ aₙ bₙ Xⁿ`, and the *diagonal* of a power series `F = ∑ a(ν) X^ν` in finitely
many variables `σ` is the one-variable series `∑ₙ a(n, …, n) Xⁿ`. These two coefficientwise
operations are how one moves between rational, algebraic and D-finite power series: the Hadamard
product of two rational series is rational, the diagonal of a bivariate rational series is
algebraic, and the Hadamard product of two D-finite series is D-finite. In two variables they are
linked: the diagonal of `f(x) g(y)` is `hadamard f g`.

The Hadamard product is associative, with identity the geometric series `mk 1 = ∑ Xⁿ = (1 - X)⁻¹`
rather than `1`, and over a commutative semiring it is commutative and bilinear. Hadamard
products with the series `∑ cⁿ Xⁿ` and `∑ n Xⁿ` are the rescaling `f(c X)` and the Euler operator
`X d/dX`. The Hadamard product with `∑ (m + n).choose m cⁿ Xⁿ`, the expansion of
`(1 - c X)⁻⁽ᵐ⁺¹⁾`, is the `m`th Hasse derivative of `Xᵐ f(c X)`.

## Main definitions

* `PowerSeries.hadamard f g`: the Hadamard product `∑ aₙ bₙ Xⁿ`, with `PowerSeries.coeff_hadamard`.
* `PowerSeries.hadamardBilin`: the Hadamard product as an `R`-bilinear map.
* `MvPowerSeries.diagonal F`: the diagonal of a power series in the finitely many variables `σ`,
  with `MvPowerSeries.coeff_diagonal`.
* `MvPowerSeries.diagonalLinearMap`: the diagonal as an `R`-linear map.

## Main results

* `PowerSeries.hadamard_comm`, `PowerSeries.hadamard_assoc`, `PowerSeries.mk_one_hadamard`:
  the Hadamard product is commutative and associative with identity `mk 1`.
* `PowerSeries.one_hadamard`, `PowerSeries.C_hadamard`, `PowerSeries.monomial_hadamard`,
  `PowerSeries.X_hadamard`: constant series keep only the constant coefficient, and a monomial
  picks out one coefficient (with the right-hand forms `PowerSeries.hadamard_one`,
  `PowerSeries.hadamard_C`, `PowerSeries.hadamard_monomial`, `PowerSeries.hadamard_X`).
* `PowerSeries.coe_hadamard`, `PowerSeries.hadamard_coe`: the Hadamard product of a polynomial and
  any series is a polynomial.
* `PowerSeries.mk_pow_hadamard`, `PowerSeries.mk_natCast_hadamard`: rescaling and the Euler
  operator as Hadamard products.
* `PowerSeries.mk_choose_mul_pow_hadamard`, `PowerSeries.factorial_smul_hadamard_mk_choose`: the
  Hadamard product with `∑ (m + n).choose m cⁿ Xⁿ` as a Hasse derivative, and `m!` times it as an
  iterated derivative; `PowerSeries.hadamard_mk_choose_mul_pow` and
  `PowerSeries.factorial_smul_hadamard_mk_choose_right` with the binomial series on the right.
* `PowerSeries.map_hadamard`, `MvPowerSeries.map_diagonal`: coefficient ring homomorphisms commute
  with Hadamard products and diagonals.
* `PowerSeries.cartier_hadamard`: Cartier operators commute with Hadamard products.
* `MvPowerSeries.diagonal_one`, `MvPowerSeries.diagonal_powerSeries`: the diagonal of `1` is `1`
  as soon as there is a variable, and the diagonal in one variable is the identity.
* `MvPowerSeries.diagonal_rename`: renaming the variables along a bijection does not change the
  diagonal.
* `MvPowerSeries.diagonal_prod_X_pow_mul`: multiplying a series by `(x₁ ⋯ x_d)ᵐ` multiplies its
  diagonal by `Xᵐ`, as soon as there is a variable.
* `MvPowerSeries.diagonal_toMvPowerSeries_mul`: the diagonal of `f(x) g(y)` is `hadamard f g`.
* `MvPowerSeries.diagonal_subst_prod_X`, `MvPowerSeries.diagonal_subst_X_mul_X`: the diagonal of
  `f(x₁ ⋯ x_d)` is `f`.
* `MvPowerSeries.diagonal_eq_mk_centralBinom_of_mul_eq_one`: the diagonal of
  `(1 - x - y)⁻¹ = ∑ (i + j).choose i xⁱ yʲ` is `∑ₙ (2n).choose n Xⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.2, p. 471 (Hadamard products).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2024, §6.1, p. 182 (Hadamard products) and Definition 6.3.1, p. 194 (diagonals).
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Appendix B.4, p. 748.

The diagonal of `(1 - x - y)⁻¹` is also computed, by Pascal's rule, in
`EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean` of AxiomMath/EnumerativeCombinatorics
(<https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0, by Colin Defant); here it follows from
Mathlib's formula `PowerSeries.coeff_subst_X_zero_add_X_one` for the coefficients of `f(x + y)`.
-/

public section

noncomputable section

open scoped Polynomial PowerSeries

namespace PowerSeries

section Hadamard

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The Hadamard product `∑ aₙ bₙ Xⁿ` of the power series `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ`. -/
def hadamard (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n f * coeff n g

/-- The coefficients of the Hadamard product are the products of the coefficients. -/
@[simp]
theorem coeff_hadamard (f g : R⟦X⟧) (n : ℕ) :
    coeff n (hadamard f g) = coeff n f * coeff n g :=
  coeff_mk _ _

@[simp]
theorem zero_hadamard (f : R⟦X⟧) : hadamard 0 f = 0 := by
  ext n; simp

@[simp]
theorem hadamard_zero (f : R⟦X⟧) : hadamard f 0 = 0 := by
  ext n; simp

theorem add_hadamard (f₁ f₂ g : R⟦X⟧) :
    hadamard (f₁ + f₂) g = hadamard f₁ g + hadamard f₂ g := by
  ext n; simp [add_mul]

theorem hadamard_add (f g₁ g₂ : R⟦X⟧) :
    hadamard f (g₁ + g₂) = hadamard f g₁ + hadamard f g₂ := by
  ext n; simp [mul_add]

@[simp]
theorem smul_hadamard (c : R) (f g : R⟦X⟧) : hadamard (c • f) g = c • hadamard f g := by
  ext n; simp [mul_assoc]

/-- The Hadamard product is associative. -/
theorem hadamard_assoc (f g h : R⟦X⟧) :
    hadamard (hadamard f g) h = hadamard f (hadamard g h) := by
  ext n; simp [mul_assoc]

/-- The geometric series `mk 1 = ∑ Xⁿ = (1 - X)⁻¹` is a left identity of the Hadamard product. -/
@[simp]
theorem mk_one_hadamard (f : R⟦X⟧) : hadamard (mk 1) f = f := by
  ext n; simp

/-- The geometric series `mk 1 = ∑ Xⁿ = (1 - X)⁻¹` is a right identity of the Hadamard product. -/
@[simp]
theorem hadamard_mk_one (f : R⟦X⟧) : hadamard f (mk 1) = f := by
  ext n; simp

/-- The constant series `1` is not an identity of the Hadamard product: it keeps only the
constant coefficient. -/
@[simp]
theorem one_hadamard (f : R⟦X⟧) : hadamard 1 f = C (constantCoeff f) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_one, coeff_C, *]

/-- The constant series `1` keeps only the constant coefficient, on the right as on the left. -/
@[simp]
theorem hadamard_one (f : R⟦X⟧) : hadamard f 1 = C (constantCoeff f) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_one, coeff_C, *]

/-- The Hadamard product with a monomial `a Xⁿ` picks out the coefficient of `Xⁿ`. -/
@[simp]
theorem monomial_hadamard (n : ℕ) (a : R) (f : R⟦X⟧) :
    hadamard (monomial n a) f = monomial n (a * coeff n f) := by
  ext k; by_cases h : k = n <;> simp [coeff_monomial, h]

/-- The Hadamard product with a monomial `a Xⁿ` picks out the coefficient of `Xⁿ`, on the right
as on the left. -/
@[simp]
theorem hadamard_monomial (n : ℕ) (a : R) (f : R⟦X⟧) :
    hadamard f (monomial n a) = monomial n (coeff n f * a) := by
  ext k; by_cases h : k = n <;> simp [coeff_monomial, h]

/-- The Hadamard product of a polynomial and an arbitrary power series is a polynomial. -/
theorem coe_hadamard (P : R[X]) (f : R⟦X⟧) :
    hadamard (P : R⟦X⟧) f =
      ((∑ i ∈ P.support, Polynomial.monomial i (P.coeff i * coeff i f) : R[X]) : R⟦X⟧) := by
  ext n
  simp +contextual [Finsupp.single_apply]

/-- The Hadamard product of an arbitrary power series and a polynomial is a polynomial. -/
theorem hadamard_coe (f : R⟦X⟧) (P : R[X]) :
    hadamard f (P : R⟦X⟧) =
      ((∑ i ∈ P.support, Polynomial.monomial i (coeff i f * P.coeff i) : R[X]) : R⟦X⟧) := by
  ext n
  simp +contextual [Finsupp.single_apply]

/-- The Hadamard product with a constant series `C a` keeps only the constant coefficient. -/
@[simp]
theorem C_hadamard (a : R) (f : R⟦X⟧) : hadamard (C a) f = C (a * constantCoeff f) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_C, *]

/-- The Hadamard product with a constant series `C a` keeps only the constant coefficient, on the
right as on the left. -/
@[simp]
theorem hadamard_C (a : R) (f : R⟦X⟧) : hadamard f (C a) = C (constantCoeff f * a) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_C, *]

/-- The Hadamard product with `X` picks out the coefficient of `X`. -/
@[simp]
theorem X_hadamard (f : R⟦X⟧) : hadamard X f = C (coeff 1 f) * X := by
  ext k; by_cases h : k = 1 <;> simp [coeff_X, h]

/-- The Hadamard product with `X` picks out the coefficient of `X`, on the right as on the
left. -/
@[simp]
theorem hadamard_X (f : R⟦X⟧) : hadamard f X = C (coeff 1 f) * X := by
  ext k; by_cases h : k = 1 <;> simp [coeff_X, h]

/-- Ring homomorphisms of the coefficients commute with Hadamard products. -/
@[simp]
theorem map_hadamard {S : Type*} [Semiring S] (φ : R →+* S) (f g : R⟦X⟧) :
    map φ (hadamard f g) = hadamard (map φ f) (map φ g) := by
  ext n; simp

/-- The Cartier operators, among them the backward shift `cartier R 1 1`, commute with Hadamard
products. -/
@[simp]
theorem cartier_hadamard (q r : ℕ) (f g : R⟦X⟧) :
    cartier R q r (hadamard f g) = hadamard (cartier R q r f) (cartier R q r g) := by
  ext n; simp

end Semiring

section CommSemiring

variable [CommSemiring R]

@[simp]
theorem hadamard_smul (c : R) (f g : R⟦X⟧) : hadamard f (c • g) = c • hadamard f g := by
  ext n; simp [mul_left_comm]

/-- The Hadamard product as an `R`-bilinear map. -/
def hadamardBilin : R⟦X⟧ →ₗ[R] R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  LinearMap.mk₂ R hadamard add_hadamard smul_hadamard hadamard_add hadamard_smul

/-- The bundled bilinear map `hadamardBilin` computes the Hadamard product. -/
@[simp]
theorem hadamardBilin_apply (f g : R⟦X⟧) : hadamardBilin f g = hadamard f g :=
  (rfl)

/-- Over a commutative semiring the Hadamard product is commutative. -/
theorem hadamard_comm (f g : R⟦X⟧) : hadamard f g = hadamard g f := by
  ext n; simp [mul_comm]

/-- The Hadamard product with the geometric series `∑ cⁿ Xⁿ` is the rescaling `f(c X)`. -/
theorem mk_pow_hadamard (c : R) (f : R⟦X⟧) : hadamard (mk (c ^ ·)) f = rescale c f := by
  ext n; simp

/-- The Hadamard product with `∑ n Xⁿ` is the Euler operator `X d/dX`. -/
theorem mk_natCast_hadamard (f : R⟦X⟧) :
    hadamard (mk fun n ↦ (n : R)) f = X * d⁄dX f := by
  ext n; cases n <;> simp [coeff_derivative, mul_comm]

/-- The Hadamard product with the geometric series `∑ cⁿ Xⁿ` is the rescaling `f(c X)`, on the
right as on the left. -/
theorem hadamard_mk_pow (c : R) (f : R⟦X⟧) : hadamard f (mk (c ^ ·)) = rescale c f := by
  rw [hadamard_comm, mk_pow_hadamard]

/-- The Hadamard product with `∑ n Xⁿ` is the Euler operator `X d/dX`, on the right as on the
left. -/
theorem hadamard_mk_natCast (f : R⟦X⟧) :
    hadamard f (mk fun n ↦ (n : R)) = X * d⁄dX f := by
  rw [hadamard_comm, mk_natCast_hadamard]

/-- The Hadamard product with `∑ (m + n).choose m cⁿ Xⁿ` is the `m`th Hasse derivative of
`Xᵐ f(c X)`. -/
theorem mk_choose_mul_pow_hadamard (m : ℕ) (c : R) (f : R⟦X⟧) :
    hadamard (mk fun n ↦ ((m + n).choose m : R) * c ^ n) f =
      hasseDeriv m (X ^ m * rescale c f) := by
  ext n
  simp [coeff_X_pow_mul, add_comm m n, mul_assoc]

/-- The **binomial identity** `m! (∑ (m + n).choose m cⁿ Xⁿ ⊙ f) = (d/dX)ᵐ (Xᵐ f(c X))`, where `⊙`
is the Hadamard product. `PowerSeries.mk_choose_mul_pow_hadamard` is the form without the factor
`m!`, with a Hasse derivative on the right. -/
theorem factorial_smul_hadamard_mk_choose (m : ℕ) (c : R) (f : R⟦X⟧) :
    (m.factorial : R) • hadamard (mk fun n ↦ ((m + n).choose m : R) * c ^ n) f =
      (d⁄dX)^[m] (X ^ m * rescale c f) := by
  rw [mk_choose_mul_pow_hadamard, Nat.cast_smul_eq_nsmul, factorial_smul_hasseDeriv]

/-- The Hadamard product with `∑ (m + n).choose m cⁿ Xⁿ` is the `m`th Hasse derivative of
`Xᵐ f(c X)`, on the right as on the left. -/
theorem hadamard_mk_choose_mul_pow (m : ℕ) (c : R) (f : R⟦X⟧) :
    hadamard f (mk fun n ↦ ((m + n).choose m : R) * c ^ n) =
      hasseDeriv m (X ^ m * rescale c f) := by
  rw [hadamard_comm, mk_choose_mul_pow_hadamard]

/-- The binomial identity `m! (f ⊙ ∑ (m + n).choose m cⁿ Xⁿ) = (d/dX)ᵐ (Xᵐ f(c X))`, with the
binomial series on the right of the Hadamard product `⊙`. -/
theorem factorial_smul_hadamard_mk_choose_right (m : ℕ) (c : R) (f : R⟦X⟧) :
    (m.factorial : R) • hadamard f (mk fun n ↦ ((m + n).choose m : R) * c ^ n) =
      (d⁄dX)^[m] (X ^ m * rescale c f) := by
  rw [hadamard_comm, factorial_smul_hadamard_mk_choose]

end CommSemiring

end Hadamard

end PowerSeries

namespace MvPowerSeries

section Diagonal

variable {σ R : Type*} [Fintype σ]

section Semiring

variable [Semiring R]

/-- The diagonal `∑ₙ a(n, …, n) Xⁿ` of a power series `∑ a(ν) X^ν` in the finitely many
variables `σ`. -/
def diagonal (F : MvPowerSeries σ R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (∑ i, Finsupp.single i n) F

/-- The coefficient of `Xⁿ` in the diagonal is the coefficient of `X^(n, …, n)`. -/
@[simp]
theorem coeff_diagonal (F : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (diagonal F) = coeff (∑ i, Finsupp.single i n) F :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem diagonal_zero : diagonal (0 : MvPowerSeries σ R) = 0 := by
  ext n; simp

theorem diagonal_add (F G : MvPowerSeries σ R) : diagonal (F + G) = diagonal F + diagonal G := by
  ext n; simp

@[simp]
theorem diagonal_smul (c : R) (F : MvPowerSeries σ R) : diagonal (c • F) = c • diagonal F := by
  ext n; simp

/-- The diagonal as an `R`-linear map. -/
def diagonalLinearMap : MvPowerSeries σ R →ₗ[R] R⟦X⟧ where
  toFun := diagonal
  map_add' := diagonal_add
  map_smul' := diagonal_smul

/-- The bundled linear map `diagonalLinearMap` computes the diagonal. -/
@[simp]
theorem diagonalLinearMap_apply (F : MvPowerSeries σ R) :
    diagonalLinearMap F = diagonal F :=
  (rfl)

/-- Ring homomorphisms of the coefficients commute with diagonals. -/
@[simp]
theorem map_diagonal {S : Type*} [Semiring S] (φ : R →+* S) (F : MvPowerSeries σ R) :
    PowerSeries.map φ (diagonal F) = diagonal (map φ F) := by
  ext n; simp

/-- The diagonal of `1` is `1` as soon as there is a variable. (Without variables, every
multi-index is diagonal and the diagonal of `1` is `mk 1 = (1 - X)⁻¹`.) -/
@[simp]
theorem diagonal_one [Nonempty σ] : diagonal (1 : MvPowerSeries σ R) = 1 := by
  classical
  ext n
  simp [coeff_one, PowerSeries.coeff_one]

/-- In one variable the diagonal is the identity. -/
@[simp]
theorem diagonal_powerSeries (f : R⟦X⟧) : diagonal (σ := Unit) f = f := by
  ext n; simp

end Semiring

/-- Renaming the variables along a bijection does not change the diagonal. -/
@[simp]
theorem diagonal_rename {τ : Type*} [Fintype τ] [CommSemiring R] (e : σ ≃ τ)
    (F : MvPowerSeries σ R) : diagonal (rename e F) = diagonal F := by
  ext n
  have h : ∑ i, Finsupp.single i n = (∑ i, Finsupp.single i n).equivMapDomain e := by
    ext i
    simp
  rw [coeff_diagonal, coeff_diagonal, h, coeff_equivMapDomain_rename]

/-- Multiplying a series by the power `(x₁ ⋯ x_d)ᵐ` of the product of all variables multiplies its
diagonal by `Xᵐ`, as soon as there is a variable. -/
theorem diagonal_prod_X_pow_mul [CommSemiring R] [Nonempty σ] (m : ℕ) (F : MvPowerSeries σ R) :
    diagonal ((∏ i, X i) ^ m * F) = PowerSeries.X ^ m * diagonal F := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← ih]
    generalize (∏ i, X i) ^ m * F = G
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have hX : (∏ i, X i : MvPowerSeries σ R) = monomial (∑ i, Finsupp.single i 1) 1 := by
        simp_rw [X_def, prod_monomial, Finset.prod_const_one]
      rw [coeff_diagonal, PowerSeries.coeff_succ_X_mul, coeff_diagonal, hX]
      simp_rw [add_comm n 1, Finsupp.single_add, Finset.sum_add_distrib]
      rw [coeff_add_monomial_mul, one_mul]

/-- The diagonal of `f(x) g(y)` is the Hadamard product of `f` and `g`. -/
theorem diagonal_toMvPowerSeries_mul [CommSemiring R] (f g : R⟦X⟧) :
    diagonal (f.toMvPowerSeries (0 : Fin 2) * g.toMvPowerSeries 1) =
      PowerSeries.hadamard f g := by
  ext n
  simpa [Fin.prod_univ_two] using
    PowerSeries.coeff_prod_toMvPowerSeries ![f, g] (∑ i, Finsupp.single i n)

end Diagonal

section Subst

variable {σ R : Type*} [Fintype σ] [Nonempty σ] [CommRing R]

/-- The diagonal of `f(x₁ ⋯ x_d)` is `f`: the power `(x₁ ⋯ x_d)ᵐ` is the diagonal monomial of
index `m`. -/
theorem diagonal_subst_prod_X (f : R⟦X⟧) :
    diagonal (f.subst (∏ i, X i : MvPowerSeries σ R)) = f := by
  classical
  have h0 : constantCoeff (∏ i, X i : MvPowerSeries σ R) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty σ›
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (constantCoeff_X i)
  have hpow (d : ℕ) : (∏ i, X i : MvPowerSeries σ R) ^ d =
      monomial (∑ i, Finsupp.single i d) 1 := by
    rw [← Finset.prod_pow]
    simp_rw [X_pow_eq]
    rw [prod_monomial, Finset.prod_const_one]
  ext n
  rw [coeff_diagonal, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0),
    finsum_eq_single _ n]
  · simp [hpow]
  · intro d hd
    have hne : (∑ i : σ, Finsupp.single i n) ≠ ∑ i, Finsupp.single i d := fun h ↦ hd ?_
    · simp [hpow, coeff_monomial, hne]
    obtain ⟨i⟩ := ‹Nonempty σ›
    simpa [Finsupp.single_apply] using (DFunLike.congr_fun h i).symm

/-- The diagonal of `f(x y)` is `f`. -/
theorem diagonal_subst_X_mul_X (f : R⟦X⟧) :
    diagonal (f.subst (X 0 * X 1 : MvPowerSeries (Fin 2) R)) = f := by
  simpa [Fin.prod_univ_two] using diagonal_subst_prod_X (σ := Fin 2) f

/-- The diagonal of `(1 - x - y)⁻¹ = ∑ (i + j).choose i xⁱ yʲ` is the generating series
`∑ₙ (2n).choose n Xⁿ` of the central binomial coefficients. -/
theorem diagonal_eq_mk_centralBinom_of_mul_eq_one {F : MvPowerSeries (Fin 2) R}
    (h : (1 - (X 0 + X 1)) * F = 1) :
    diagonal F = PowerSeries.mk fun n ↦ (n.centralBinom : R) := by
  -- `F` is the geometric series `∑ₖ (x + y)ᵏ`, since `1 - x - y` is a unit.
  have hs : PowerSeries.HasSubst (X 0 + X 1 : MvPowerSeries (Fin 2) R) :=
    .of_constantCoeff_zero (by simp)
  have hG : (1 - (X 0 + X 1)) *
      (PowerSeries.mk 1 : R⟦X⟧).subst (X 0 + X 1 : MvPowerSeries (Fin 2) R) = 1 := by
    have := congrArg (PowerSeries.substAlgHom hs) (PowerSeries.mk_one_mul_one_sub_eq_one R)
    rw [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at this
    simpa [mul_comm] using this
  rw [(IsUnit.of_mul_eq_one _ hG).mul_left_cancel (h.trans hG.symm)]
  ext n
  simp [PowerSeries.coeff_subst_X_zero_add_X_one, Fin.sum_univ_two, Nat.centralBinom, two_mul]

end Subst

end MvPowerSeries
