/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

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
`X d/dX`.

## Main definitions

* `PowerSeries.hadamard f g`: the Hadamard product `∑ aₙ bₙ Xⁿ`, with `PowerSeries.coeff_hadamard`.
* `PowerSeries.hadamardBilin`: the Hadamard product as an `R`-bilinear map.
* `MvPowerSeries.diagonal F`: the diagonal of a power series in the finitely many variables `σ`,
  with `MvPowerSeries.coeff_diagonal`.
* `MvPowerSeries.diagonalLinearMap`: the diagonal as an `R`-linear map.

## Main results

* `PowerSeries.hadamard_comm`, `PowerSeries.hadamard_assoc`, `PowerSeries.mk_one_hadamard`:
  the Hadamard product is commutative and associative with identity `mk 1`.
* `PowerSeries.one_hadamard`, `PowerSeries.monomial_hadamard`: the constant series `1` keeps only
  the constant coefficient, and a monomial picks out one coefficient (with the right-hand forms
  `PowerSeries.hadamard_one`, `PowerSeries.hadamard_monomial`).
* `PowerSeries.mk_pow_hadamard`, `PowerSeries.mk_natCast_hadamard`: rescaling and the Euler
  operator as Hadamard products.
* `PowerSeries.map_hadamard`: coefficient ring homomorphisms commute with Hadamard products.
* `PowerSeries.coeff_toMvPowerSeries`: the coefficients of a one-variable series placed in the
  variable `i` of a multivariate series ring.
* `MvPowerSeries.diagonal_one`, `MvPowerSeries.diagonal_powerSeries`: the diagonal of `1` is `1`
  as soon as there is a variable, and the diagonal in one variable is the identity.
* `MvPowerSeries.diagonal_toMvPowerSeries_mul`: the diagonal of `f(x) g(y)` is `hadamard f g`.
* `MvPowerSeries.diagonal_subst_prod_X`, `MvPowerSeries.diagonal_subst_X_mul_X`: the diagonal of
  `f(x₁ ⋯ x_d)` is `f`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.2, p. 471 (Hadamard products).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2024, §6.1, p. 182 (Hadamard products) and Definition 6.3.1, p. 194 (diagonals).
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Appendix B.4, p. 748.
-/

public section

noncomputable section

open scoped PowerSeries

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

/-- Ring homomorphisms of the coefficients commute with Hadamard products. -/
@[simp]
theorem map_hadamard {S : Type*} [Semiring S] (φ : R →+* S) (f g : R⟦X⟧) :
    map φ (hadamard f g) = hadamard (map φ f) (map φ g) := by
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
@[simp]
theorem mk_pow_hadamard (c : R) (f : R⟦X⟧) : hadamard (mk (c ^ ·)) f = rescale c f := by
  ext n; simp

/-- The Hadamard product with `∑ n Xⁿ` is the Euler operator `X d/dX`. -/
@[simp]
theorem mk_natCast_hadamard (f : R⟦X⟧) :
    hadamard (mk fun n ↦ (n : R)) f = X * d⁄dX f := by
  ext n; cases n <;> simp [coeff_derivative, mul_comm]

end CommSemiring

end Hadamard

section ToMvPowerSeries

variable {σ R : Type*} [CommSemiring R]

/-- The coefficients of a one-variable series placed in the variable `i`: the coefficient of
`X i ^ m` is the coefficient of `Xᵐ`, and the coefficients of all other monomials vanish. -/
theorem coeff_toMvPowerSeries [DecidableEq σ] (i : σ) (f : R⟦X⟧) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (f.toMvPowerSeries i) =
      if e = Finsupp.single i (e i) then coeff (e i) f else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, e = Finsupp.single i m := ⟨_, h⟩
    -- `Function.Embedding.punit i` is defined as the constant map `fun _ ↦ i`; Mathlib has no
    -- coercion lemma for it.
    have hi : (fun _ : Unit ↦ i) = ⇑(Function.Embedding.punit i) := rfl
    have he : Finsupp.single i m =
        Finsupp.embDomain (Function.Embedding.punit i) (Finsupp.single () m) := by
      rw [Finsupp.embDomain_single]; rfl
    rw [Finsupp.single_eq_same, toMvPowerSeries_apply, hi, he,
      MvPowerSeries.coeff_embDomain_rename, coeff_coeToMvPowerSeries]
  · rw [toMvPowerSeries_apply]
    refine MvPowerSeries.coeff_rename_eq_zero _ f fun ⟨x, hx⟩ ↦ h ?_
    rw [Finsupp.unique_single x, Finsupp.mapDomain_single] at hx
    simp [← hx]

/-- The coefficients of the product `f(x) g(y)` of two one-variable series placed in the two
variables `x = X 0` and `y = X 1`: the coefficient of `xⁱ yʲ` is `aᵢ bⱼ`. -/
theorem coeff_toMvPowerSeries_zero_mul_toMvPowerSeries_one (f g : R⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (f.toMvPowerSeries 0 * g.toMvPowerSeries 1) =
      coeff (e 0) f * coeff (e 1) g := by
  have he : Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
    ext j; fin_cases j <;> simp
  rw [MvPowerSeries.coeff_mul,
    Finset.sum_eq_single (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
  · simp [coeff_toMvPowerSeries]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    simp only [coeff_toMvPowerSeries]
    split_ifs with hp hq <;> try simp only [zero_mul, mul_zero]
    refine absurd ?_ hne
    have h0 : p 0 = e 0 := by
      rw [← hpq, Finsupp.add_apply, hq]; simp
    have h1 : q 1 = e 1 := by
      rw [← hpq, Finsupp.add_apply, hp]; simp
    rw [hp, hq, h0, h1]
  · simp [Finset.mem_antidiagonal, he]

end ToMvPowerSeries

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

/-- The diagonal as an `R`-linear map. -/
def diagonalLinearMap : MvPowerSeries σ R →ₗ[R] R⟦X⟧ where
  toFun := diagonal
  map_add' F G := by ext n; simp
  map_smul' c F := by ext n; simp

/-- The bundled linear map `diagonalLinearMap` computes the diagonal. -/
@[simp]
theorem diagonalLinearMap_apply (F : MvPowerSeries σ R) :
    diagonalLinearMap F = diagonal F :=
  (rfl)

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

/-- The diagonal of `f(x) g(y)` is the Hadamard product of `f` and `g`. -/
theorem diagonal_toMvPowerSeries_mul [CommSemiring R] (f g : R⟦X⟧) :
    diagonal (f.toMvPowerSeries (0 : Fin 2) * g.toMvPowerSeries 1) =
      PowerSeries.hadamard f g := by
  ext n
  simp [PowerSeries.coeff_toMvPowerSeries_zero_mul_toMvPowerSeries_one]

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

end Subst

end MvPowerSeries
