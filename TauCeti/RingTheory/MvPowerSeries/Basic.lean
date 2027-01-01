/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Polynomials as power series

`MvPolynomial.coe_finsuppProd_pow` moves a finitely supported product of polynomial powers
through the coercion to multivariate power series. It lets coefficient computations for such
products use the polynomial API, for example when substituting polynomials into power series.
`MvPolynomial.constantCoeff_coe` identifies the constant coefficient before and after coercion
using Mathlib's `MvPolynomial.coeff_coe`, and `MvPolynomial.isUnit_coe_prod_X_pow_iff` shows that
a monomial `∏ X_i ^ e_i` is a unit in `R⟦X_σ⟧` only when all its exponents vanish.
`MvPolynomial.coe_map` moves a change of coefficients along a ring homomorphism through the
coercion, and `MvPolynomial.coe_neg` and `MvPolynomial.coe_sub` do the same for negation and
subtraction over a commutative ring. `MvPolynomial.coe_sum_smul_X` writes a finite linear
combination of polynomial variables as a sum of constant multiples of power-series variables, and
`MvPolynomial.coe_finsupp_single` reads a basis vector `single x p` of polynomial chains
coordinatewise as the basis vector `Pi.single x p` of functions to power series.
Otherwise the coefficient semiring need only be commutative; no norm or topology is required.

`MvPowerSeries.isScalarTower_right` records that coefficientwise left scalar multiplication on
`MvPowerSeries σ A` forms a scalar tower with power-series multiplication, `MvPowerSeries.X_ne_zero`
records that every coordinate variable `X s` is nonzero over a nontrivial semiring, and
`MvPowerSeries.C_add_X_ne_zero` that so is every `C r + X i`,
`MvPowerSeries.coeff_X_add_X_pow` is the binomial formula for the coefficients of `(X + Y) ^ n` in
`R⟦X, Y⟧` (the power-series counterpart of `MvPolynomial.coeff_add_pow`, over any semiring), and
`MvPowerSeries.mem_support` bridges `Function.support` with `MvPowerSeries.coeff`, while
`support_zero`, `support_add`, `support_smul_subset`, `support_neg`, and `support_sub` relate the
support to the additive operations and scalar multiplication, for any additive coefficients and
any scalar semiring;
`MvPowerSeries.constantCoeff_eq_zero_of_degree_ne_zero` detects a vanishing constant coefficient,
`MvPowerSeries.constantCoeff_monomial_of_ne_zero` is the case of a nonconstant monomial,
and `MvPowerSeries.constantCoeffAlgHom A` is the constant coefficient as an `A`-algebra
homomorphism.
`MvPowerSeries.coeff_map_mul_mem` shows that left
multiplication by a scalar power series preserves membership of coefficients in a submodule, and
`MvPowerSeries.coeff_mul_mem_of_lt` that the coefficient of `f * g` at `n` lies in a non-unital
subsemiring if `f` has no constant term and the coefficients of `f` at all `m ≤ n` and those of `g`
at all `m < n` do.
`MvPowerSeries.map_injective` and `MvPowerSeries.mem_range_map_iff` say that a change of
coefficients along an injective homomorphism is injective, and that its range consists of the power
series whose coefficients all come from the smaller semiring.
More generally, `MvPowerSeries.eq_of_forall_map_eq` says that series are determined by their
coefficient extensions along a jointly injective family of homomorphisms.
`MvPowerSeries.zero_apply`, `MvPowerSeries.add_apply` and `MvPowerSeries.map_apply` compute
coefficients written as function values, the form shared with series whose coefficients lie in a
module.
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

/-- A product of powers of the variables is a unit as a power series exactly when all the exponents
vanish, that is, when it is `1`. -/
theorem isUnit_coe_prod_X_pow_iff [Nontrivial R] [Fintype σ] {e : σ → ℕ} :
    IsUnit ((∏ i, X i ^ e i : MvPolynomial σ R) : MvPowerSeries σ R) ↔ ∀ i, e i = 0 := by
  refine ⟨fun h i => ?_, fun h => by simp [h]⟩
  have hc := MvPowerSeries.isUnit_constantCoeff _ h
  rw [constantCoeff_coe, map_prod] at hc
  by_contra hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, constantCoeff_X, zero_pow hi])]
    at hc
  exact not_isUnit_zero hc

/-- The coercion of polynomials to power series commutes with changing the coefficients along a ring
homomorphism. -/
@[simp, norm_cast]
theorem coe_map {S : Type*} [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p : MvPowerSeries σ S) = MvPowerSeries.map f (p : MvPowerSeries σ R) := by
  ext s
  rw [coeff_coe, coeff_map, MvPowerSeries.coeff_map, coeff_coe]

/-- The coercion of polynomials to power series commutes with products of powers. -/
@[simp, norm_cast]
theorem coe_finsuppProd_pow (a : σ → MvPolynomial τ R) (d : σ →₀ ℕ) :
    ((d.prod fun s n ↦ a s ^ n : MvPolynomial τ R) : MvPowerSeries τ R) =
      d.prod fun s n ↦ (a s : MvPowerSeries τ R) ^ n := by
  simpa only [map_pow, coeToMvPowerSeries.ringHom_apply] using
    map_finsuppProd (coeToMvPowerSeries.ringHom (σ := τ) (R := R)) d (fun s n ↦ a s ^ n)

/-- A finite linear combination of polynomial variables, viewed as a power series. -/
theorem coe_sum_smul_X {ι : Type*} (s : Finset ι) (c : ι → R) (v : ι → σ) :
    ((∑ i ∈ s, c i • X (v i) : MvPolynomial σ R) : MvPowerSeries σ R) =
      ∑ i ∈ s, MvPowerSeries.C (c i) * MvPowerSeries.X (v i) := by
  rw [← coeToMvPowerSeries.ringHom_apply, map_sum]
  simp only [coeToMvPowerSeries.ringHom_apply, coe_smul, coe_X, MvPowerSeries.smul_eq_C_mul]

/-- The finitely supported function `single x p`, read coordinatewise as power series, is the
function `Pi.single x p` with its value read as a power series. -/
theorem coe_finsupp_single {ι : Type*} [DecidableEq ι] (x : ι) (p : MvPolynomial σ R) :
    (fun y => ((Finsupp.single x p y : MvPolynomial σ R) : MvPowerSeries σ R)) =
      Pi.single x (p : MvPowerSeries σ R) := by
  funext y
  rw [Finsupp.apply_single' _ coe_zero, Finsupp.coe_single]

section CommRing

variable {σ R : Type*} [CommRing R]

/-- The coercion of polynomials to power series commutes with negation. -/
@[simp, norm_cast]
theorem coe_neg (p : MvPolynomial σ R) :
    ((-p : MvPolynomial σ R) : MvPowerSeries σ R) = -(p : MvPowerSeries σ R) :=
  map_neg (coeToMvPowerSeries.ringHom (σ := σ) (R := R)) p

/-- The coercion of polynomials to power series commutes with subtraction. -/
@[simp, norm_cast]
theorem coe_sub (p q : MvPolynomial σ R) :
    ((p - q : MvPolynomial σ R) : MvPowerSeries σ R) = (p : MvPowerSeries σ R) - q :=
  map_sub (coeToMvPowerSeries.ringHom (σ := σ) (R := R)) p q

end CommRing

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

/-- Over a nontrivial semiring, the power series `C r + X i` is nonzero: its coefficient of `X i`
is `1`. -/
theorem C_add_X_ne_zero {σ : Type*} [Nontrivial R] (r : R) (i : σ) :
    (C r + X i : MvPowerSeries σ R) ≠ 0 := fun h ↦ by
  classical
  simpa [coeff_C] using congrArg (coeff (Finsupp.single i 1)) h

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

/-- Every coefficient of the zero series is zero, stated with function application, as for series
whose coefficients lie in a module. -/
@[simp]
protected theorem zero_apply {σ A : Type*} [Zero A] (n : σ →₀ ℕ) : (0 : MvPowerSeries σ A) n = 0 :=
  (rfl)

/-- The coefficients of a sum of series are the sums of the coefficients, stated with function
application, as for series whose coefficients lie in a module. -/
@[simp]
protected theorem add_apply {σ A : Type*} [AddMonoid A] (P Q : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    (P + Q) n = P n + Q n :=
  (rfl)

/-- `MvPowerSeries.coeff_map` stated with function application, the coefficient access shared
with series whose coefficients lie in a module. -/
protected theorem map_apply {σ A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (P : MvPowerSeries σ A) (n : σ →₀ ℕ) : map f P n = f (P n) :=
  coeff_map f n P

/-- An exponent `α` belongs to `f.support` if and only if `coeff α f ≠ 0`. -/
theorem mem_support {σ : Type*} {f : MvPowerSeries σ R} {α : σ →₀ ℕ} :
    α ∈ f.support ↔ coeff α f ≠ 0 := by
  simp only [coeff_apply]
  exact Function.mem_support

/-- A monomial `c t ^ k` with `k ≠ 0` has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_monomial_of_ne_zero {σ : Type*} {k : σ →₀ ℕ} (hk : k ≠ 0) (c : R) :
    constantCoeff (monomial k c) = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial_ne hk.symm]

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

/-- A change of coefficients along an injective ring homomorphism is injective. This is the
multivariate analogue of `PowerSeries.map_injective`. -/
theorem map_injective {σ S : Type*} [Semiring S] (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (map (σ := σ) φ) := fun f g h ↦
  MvPowerSeries.ext fun n ↦ hφ (by simpa only [coeff_map] using congrArg (coeff n) h)

/-- Series over `A` are determined by their coefficient extensions along a jointly injective
family of maps. -/
theorem eq_of_forall_map_eq {σ ι A : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f)) {P Q : MvPowerSeries σ A}
    (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q := by
  ext d
  exact hf (funext fun i ↦ by simpa using congrArg (coeff d) (h i))

/-- A power series arises by a change of coefficients along `φ` exactly when all its coefficients
are values of `φ`. -/
theorem mem_range_map_iff {σ S : Type*} [Semiring S] {φ : R →+* S} {f : MvPowerSeries σ S} :
    f ∈ Set.range (map (σ := σ) φ) ↔ ∀ n, coeff n f ∈ Set.range φ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ n
    exact ⟨coeff n g, (coeff_map φ n g).symm⟩
  · choose u hu using h
    let g : MvPowerSeries σ R := u
    have hg (n : σ →₀ ℕ) : coeff n g = u n := coeff_apply g n
    exact ⟨g, MvPowerSeries.ext fun n ↦ by rw [coeff_map, hg, hu]⟩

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

/-- If `f` has no constant term, and the coefficients of `f` at all `m ≤ n` and those of `g` at all
`m < n` lie in a non-unital subsemiring `s`, then so does the coefficient of `f * g` at `n`.
This is the step of an induction on `n` for an equation `g = c + f * g`. -/
theorem coeff_mul_mem_of_lt {σ S : Type*} [SetLike S R] [NonUnitalSubsemiringClass S R] {s : S}
    {f g : MvPowerSeries σ R} {n : σ →₀ ℕ} (hf0 : constantCoeff f = 0)
    (hf : ∀ m ≤ n, coeff m f ∈ s) (hg : ∀ m < n, coeff m g ∈ s) :
    coeff n (f * g) ∈ s := by
  classical
  rw [coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h0 : p.1 = 0
  · simp [h0, hf0]
  · exact mul_mem (hf _ (hp ▸ le_self_add))
      (hg _ (hp ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 h0)))

section ConstantCoeff

variable (A : Type*) {σ S : Type*} [CommSemiring A] [Semiring S] [Algebra A S]

/-- The constant coefficient `MvPowerSeries σ S → S`, that is, evaluation at `0`, as a
homomorphism of `A`-algebras. -/
noncomputable def constantCoeffAlgHom : MvPowerSeries σ S →ₐ[A] S where
  toRingHom := constantCoeff
  commutes' r := by rw [RingHom.toFun_eq_coe, algebraMap_apply, constantCoeff_C]

variable {A}

/-- `MvPowerSeries.constantCoeffAlgHom A` evaluates to the constant coefficient. -/
@[simp]
theorem constantCoeffAlgHom_apply (f : MvPowerSeries σ S) :
    constantCoeffAlgHom A f = constantCoeff f :=
  (rfl)

end ConstantCoeff

end MvPowerSeries
