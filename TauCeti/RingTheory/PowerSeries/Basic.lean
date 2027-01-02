/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.Regular
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination

/-!
# Complements on power series

Mathlib's `PowerSeries.constantCoeff` is the constant coefficient `S⟦X⟧ → S` as a ring
homomorphism. This file records it as a homomorphism of `A`-algebras for any commutative semiring
`A` over which `S` is an algebra: evaluation at `X = 0`. It also records how a change of
coefficients `map f` acts on the constant coefficient.

## Main definitions

* `PowerSeries.coeffZ f k`: the coefficient of `f` at an integer index, zero at negative indices.
* `PowerSeries.lowerConvolution`: the strictly lower part of a Cauchy product coefficient.
* `PowerSeries.constantCoeffAlgHom A`: the constant coefficient `S⟦X⟧ →ₐ[A] S`.
* `PowerSeries.mapEquiv σ`: the isomorphism `R⟦X⟧ ≃+* S⟦X⟧` induced by `σ : R ≃+* S`.
* `PowerSeries.constantCoeffAlgebra`: `R` as an `R⟦X⟧`-algebra through the constant coefficient.

## Main results

* `Polynomial.coe_mul_sub_mul_coe_mul`: a common polynomial factor scales the residual
  `a - f * b` by that factor.
* `PowerSeries.coeff_mul_coe_eq_sum_coeffZ`: the coefficients of `f q` for a polynomial `q` of
  degree at most `n` in terms of `coeffZ`.
* `TauCeti.surjective_sum_mul_map_of_surjective_constantCoeff` lifts solvability of
  a finite sum of coefficient maps from the constant coefficient to the full power series.
* `TauCeti.eq_of_eq_add_C_mul_X_pow_mul`: for `d > 0`, the equation `D = B + a X ^ d D` has at
  most one solution `D`.
* `PowerSeries.constantCoeffAlgHom_comp_toAlgHom`: evaluation at `X = 0` is a retraction of the
  inclusion of constants.
* `PowerSeries.coeff_eq_apply_single`, `PowerSeries.map_apply` and `PowerSeries.mk_apply_single`:
  coefficients written as function values, the form shared with series whose coefficients lie in a
  module.
* `PowerSeries.eq_of_forall_map_eq`: series are determined by their coefficient extensions along a
  jointly injective family of homomorphisms.
* `PowerSeries.map_map_intCastRingHom`: mapping an integral power series to `R` and then along
  `R →+* S` is mapping it to `S`.
* `PowerSeries.constantCoeff_map`: a change of coefficients `map f` acts on the constant
  coefficient by `f`, as `MvPowerSeries.constantCoeff_map` does for multivariate power series.
* `PowerSeries.pi_map_injective`: a family of coefficient maps that is jointly injective on `R` is
  jointly injective on `R⟦X⟧`.
* `PowerSeries.map_symm_map` and `PowerSeries.map_map_symm` cancel inverse coefficient changes.
* `PowerSeries.mapAlgHom_id`, `PowerSeries.mapAlgHom_comp`: the change of coefficients along
  algebra homomorphisms respects identities and composition.
* `PowerSeries.map_map_algebraMap`: extending the coefficients to an `A`-algebra `S` and then
  mapping along `S →ₐ[A] T` is extending them to `T`.
* `PowerSeries.X_mul_mk_sub_succ` expresses the series of successive differences of a sequence
  in terms of the original series and its constant term.
* `PowerSeries.mk_mul_one_sub_X_eq`: if `b d + a (d + 1) = a d + c (d + 1)` for all integers `d`
  and `a`, `b` vanish at `d₀ - 1`, then the series of `a`, `b`, `c` from degree `d₀` satisfy
  `(1 - X) H_a = H_c - X H_b`.
* `PowerSeries.instCharZero`: power series over a semiring of characteristic zero have
  characteristic zero.
* `PowerSeries.invertibleOfNat`, `PowerSeries.invOf_ofNat`: a numeral that is invertible in the
  coefficients is invertible in the power series, with the constant series of its inverse as
  inverse.
* `PowerSeries.coeff_mul_of_ne_zero`: for `k ≠ 0`, the `Xᵏ`-coefficient of `f * g` is
  `f₀ * gₖ + fₖ * g₀ + Σ_{0 < i < k} fᵢ * g_{k - i}`.
* `PowerSeries.coeff_succ_mul_eq_add_sum`: the `Xⁿ⁺¹`-coefficient of `f * g` is
  `f₀ * gₙ₊₁ + Σ_{j ≤ n} fₙ₊₁₋ⱼ * gⱼ`.
* `PowerSeries.coeff_mul_eq_coeff_zero_mul_add_lowerConvolution`: every product coefficient is
  its constant first-factor term plus the strictly lower convolution, over any semiring.
* `PowerSeries.coeff_mul_of_constantCoeff_eq_zero_right`: if `g` has zero constant term, the
  degree-`n` coefficient of `f * g` uses only coefficients of `f` below degree `n`.
* `PowerSeries.coeff_mul_mk_of_apply_zero`: the coefficients of `f * mk g` when `g 0 = 0`.
* `PowerSeries.coeff_pow_nonneg`: over a preordered semiring with `0 ≤ 1`, monotone addition
  and monotone left multiplication by nonnegative elements, nonnegativity through degree `k`
  is preserved by natural powers.
* `PowerSeries.mk_add`, `PowerSeries.C_mul_mk`: `PowerSeries.mk` is additive and commutes with
  multiplication by constants.
* `PowerSeries.coeff_apply_pow_mul`: the coefficients of `c (r ^ m * x)` for a multiplicative map
  `c` to power series that sends `r` to a constant.
* `PowerSeries.exists_degree_lt_coe_eq`: a power series whose coefficients vanish from `d₀` on is a
  polynomial of degree less than `d₀`.
* `PowerSeries.apply_coeff_X_pow_mul_mul_pow` gives the weighted coefficient of `X ^ k * f`
  in degree `n + k` as `v (f.coeff n) * c ^ n * c ^ k` for any monoid-valued function `v`.
* `PowerSeries.coeff_neg_X_pow_mul`: the `Xᵏ`-coefficient of `(-X) ^ n * f` is
  `(-1) ^ n * coeff (k - n) f` for `n ≤ k` and `0` otherwise.
* `PowerSeries.not_finite`: over a nontrivial commutative ring `R`, `R⟦X⟧` is not a finite
  `R`-module.
* `PowerSeries.algebraMap_polynomial_powerSeries`: `algebraMap R[X] R⟦X⟧` is the canonical
  polynomial-to-power-series coercion.
* `PowerSeries.algebraMap_X`, `PowerSeries.algebraMap_C`, `PowerSeries.X_smul_eq_X_mul`,
  `PowerSeries.C_smul_C`: for an `A`-algebra `S`, the values of `algebraMap A⟦X⟧ S⟦X⟧` on the
  variable and on constants, the action of the variable of `A⟦X⟧` on `S⟦X⟧`, and the action of the
  constants of `A⟦X⟧` on those of `S⟦X⟧`.
* `LinearMap.map_coeff_C_mul_map_algebraMap`: an `A`-linear map `φ` acts on the coefficients of
  `x g`, for a constant `x` and a series `g` over `A`, by sending them to those of `φ(x) g`.
* `PowerSeries.algHom_X`: homomorphisms of `A⟦X⟧`-algebras between power series rings fix `X`.
* `Polynomial.coeff_coe_eq_zero_of_degree_lt`: a polynomial of degree less than `s`, viewed as a
  power series, has zero coefficients from `s` on.
* `Polynomial.coe_sum`, `Polynomial.smul_eq_coe_mul`: viewing polynomials as power series
  commutes with finite sums, and a polynomial acts on power series by multiplication.
* `Polynomial.coe_one_sub_X_pow_pow`: the polynomial `(1 - X ^ N) ^ k`, viewed as a power series,
  is `(1 - X ^ N) ^ k`, over every ring.
* `Polynomial.coe_comp`: the image of `f.comp g` in `A⟦X⟧` is `f`, with coefficients mapped by
  `PowerSeries.C`, evaluated at the image of `g`.
* `Polynomial.isRegular_coe_of_ne_zero`: over a ring without zero divisors, a nonzero polynomial
  is a nonzerodivisor in the power series ring.
* `Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq`: a polynomial in `X⁻¹` which is a power series
  in `X` has the same constant coefficient as that power series.

## Source

`PowerSeries.X_mul_mk_sub_succ` adapts the tail identity `Quintic.Counting.distributionSeries_eq`
from the Igusa formalization (`Quintic/Counting/FiniteTail.lean`) to unshifted series over
arbitrary rings.
-/

public section

open scoped PowerSeries

namespace PowerSeries

section CoeffZ

variable {R : Type*} [Semiring R]

/-- The coefficient `c_k` of the power series `f` at an integer index, `0` for `k < 0`. -/
noncomputable def coeffZ (f : PowerSeries R) (k : ℤ) : R :=
  if k < 0 then 0 else PowerSeries.coeff k.toNat f

/-- The defining formula of `coeffZ`. -/
theorem coeffZ_def (f : PowerSeries R) (k : ℤ) :
    coeffZ f k = if k < 0 then 0 else PowerSeries.coeff k.toNat f := (rfl)

/-- At a natural index `coeffZ` is the coefficient. -/
@[simp high]
theorem coeffZ_natCast (f : PowerSeries R) (k : ℕ) : coeffZ f k = PowerSeries.coeff k f := by
  simp [coeffZ_def]

/-- At a negative index `coeffZ` vanishes. -/
@[simp]
theorem coeffZ_of_neg (f : PowerSeries R) {k : ℤ} (hk : k < 0) : coeffZ f k = 0 := by
  simp [coeffZ_def, hk]

/-- At a nonnegative index `coeffZ` is the coefficient. -/
@[simp]
theorem coeffZ_of_nonneg (f : PowerSeries R) {k : ℤ} (hk : 0 ≤ k) :
    coeffZ f k = PowerSeries.coeff k.toNat f := by
  simp [coeffZ_def, hk]

end CoeffZ

end PowerSeries

namespace TauCeti

open Finset Function

/-- A finite sum of coefficientwise ring endomorphisms with power-series multipliers is
surjective if its reduction on constant coefficients is surjective. -/
theorem surjective_sum_mul_map_of_surjective_constantCoeff {R ι : Type*} [Ring R]
    (s : Finset ι) (a : ι → R⟦X⟧) (τ : ι → R →+* R)
    (hlead : Surjective (fun x => ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i x)) :
    Surjective (fun x => ∑ i ∈ s, a i * PowerSeries.map (τ i) x) := by
  classical
  intro b
  let lower (n : ℕ) (c : ℕ → R) : R :=
    ∑ i ∈ s, ∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)
  let solve (n : ℕ) (c : ℕ → R) := surjInv hlead (PowerSeries.coeff n b - lower n c)
  let step (n : ℕ) (prev : ∀ j < n, R) : R :=
    solve n (fun j => if h : j < n then prev j h else 0)
  let c : ℕ → R := fun n => Nat.strongRecOn n step
  have hc_step (n : ℕ) : c n = solve n (fun j => if j < n then c j else 0) := by
    simpa only [c, step, dite_eq_ite] using Nat.strongRecOn_eq step n
  have hc (n : ℕ) : ∑ i ∈ s, PowerSeries.constantCoeff (a i) * τ i (c n) =
      PowerSeries.coeff n b - lower n c := by
    rw [hc_step]
    have h : lower n (fun j => if j < n then c j else 0) = lower n c := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      simp [mem_range.mp hj]
    simpa only [solve, h] using
      rightInverse_surjInv hlead (PowerSeries.coeff n b - lower n c)
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n => ?_⟩
  have hmul (i : ι) :
      PowerSeries.coeff n (a i * PowerSeries.map (τ i) (PowerSeries.mk c)) =
        (∑ j ∈ range n, PowerSeries.coeff (n - j) (a i) * τ i (c j)) +
          PowerSeries.constantCoeff (a i) * τ i (c n) := by
    rw [PowerSeries.coeff_mul, ← Nat.sum_antidiagonal_swap,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sum, hmul, sum_add_distrib, hc, lower]
  abel

/-- For `d > 0`, a power series `D` with `D = B + a X ^ d D` is determined by `B`, since the
coefficient of `X ^ n` in `a X ^ d D` uses only the coefficients of `D` below `n`. -/
theorem eq_of_eq_add_C_mul_X_pow_mul {R : Type*} [Semiring R] {B D₁ D₂ : R⟦X⟧} {a : R} {d : ℕ}
    (hd : 0 < d) (h₁ : D₁ = B + PowerSeries.C a * PowerSeries.X ^ d * D₁)
    (h₂ : D₂ = B + PowerSeries.C a * PowerSeries.X ^ d * D₂) : D₁ = D₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h₁, h₂]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [ih (n - d) (by omega)]
    · rfl

end TauCeti

namespace PowerSeries

section ConstantCoeff

variable (A : Type*) {S : Type*} [CommSemiring A] [Semiring S] [Algebra A S]

/-- The constant coefficient `S⟦X⟧ → S`, that is, evaluation at `X = 0`, as a homomorphism of
`A`-algebras. -/
noncomputable def constantCoeffAlgHom : S⟦X⟧ →ₐ[A] S where
  toRingHom := constantCoeff
  commutes' a := by rw [RingHom.toFun_eq_coe, algebraMap_apply, constantCoeff_C]

variable {A}

@[simp]
theorem constantCoeffAlgHom_apply (f : S⟦X⟧) : constantCoeffAlgHom A f = constantCoeff f := (rfl)

/-- As a ring homomorphism, `PowerSeries.constantCoeffAlgHom` is `PowerSeries.constantCoeff`. -/
@[simp]
theorem constantCoeffAlgHom_toRingHom :
    (constantCoeffAlgHom A (S := S) : S⟦X⟧ →+* S) = constantCoeff :=
  (rfl)

/-- Evaluation at `X = 0` is a retraction of the inclusion of constants. -/
@[simp]
theorem constantCoeffAlgHom_comp_toAlgHom {S : Type*} [CommSemiring S] [Algebra A S] :
    (constantCoeffAlgHom A).comp (IsScalarTower.toAlgHom A S S⟦X⟧) = AlgHom.id A S :=
  AlgHom.ext fun s ↦ by simp

end ConstantCoeff

/-- `R` as an `R⟦X⟧`-algebra through the constant coefficient, so that `X` acts on `R` as zero. It
is meant as a local instance, to view `R` as the fibre of `R⟦X⟧` at `X = 0`. -/
noncomputable abbrev constantCoeffAlgebra {R : Type*} [CommSemiring R] : Algebra R⟦X⟧ R :=
  constantCoeff.toAlgebra

section Map

variable {R S : Type*} [Semiring R] [Semiring S]

/-- On a single variable, the univariate and multivariate coefficient maps agree. -/
theorem map_eq_mvPowerSeries_map (f : R →+* S) :
    PowerSeries.map f = MvPowerSeries.map (σ := Unit) f := by
  refine RingHom.ext fun φ ↦ PowerSeries.ext fun n ↦ ?_
  exact (PowerSeries.coeff_map f n φ).trans
    (MvPowerSeries.coeff_map f (Finsupp.single () n) φ).symm

/-- The coefficient of `X ^ n` in a one-variable series is its value at the exponent `n`, the
coefficient access shared with series whose coefficients lie in a module. -/
theorem coeff_eq_apply_single {A : Type*} [Semiring A] (P : PowerSeries A) (n : ℕ) :
    coeff n P = P (Finsupp.single () n) :=
  (rfl)

/-- `PowerSeries.coeff_map` stated with function application at an exponent, as for series whose
coefficients lie in a module. -/
protected theorem map_apply {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (P : PowerSeries A) (n : Unit →₀ ℕ) : map f P n = f (P n) :=
  MvPowerSeries.coeff_map f n P

/-- One-variable series over `A` are determined by their coefficient extensions along a jointly
injective family of maps. -/
theorem eq_of_forall_map_eq {ι A : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f)) {P Q : PowerSeries A}
    (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q :=
  MvPowerSeries.eq_of_forall_map_eq hf h

/-- The value of `PowerSeries.mk f` at the exponent `n` is `f n`, for coefficients in any type. -/
theorem mk_apply_single {A : Type*} (f : ℕ → A) (n : ℕ) : mk f (Finsupp.single () n) = f n :=
  congrArg f Finsupp.single_eq_same

/-- An integral power series mapped to `R` and then along `f : R →+* S` is the same series mapped
directly to `S`. -/
@[simp]
theorem map_map_intCastRingHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (φ : ℤ⟦X⟧) :
    map f (map (Int.castRingHom R) φ) = map (Int.castRingHom S) φ := by
  rw [← RingHom.comp_apply, ← map_comp, RingHom.ext_int (f.comp (Int.castRingHom R))]

/-- A change of coefficients `map f` acts on the constant coefficient by `f`. -/
@[simp]
theorem constantCoeff_map (f : R →+* S) (φ : R⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- A power series is determined by its images under a family of coefficient maps if the
coefficients are determined by theirs. For one map this is `PowerSeries.map_injective`. -/
theorem pi_map_injective {ι : Type*} {S : ι → Type*} [∀ i, Semiring (S i)] {f : ∀ i, R →+* S i}
    (hf : Function.Injective (RingHom.pi f)) :
    Function.Injective (RingHom.pi fun i ↦ map (f i)) := fun φ ψ h ↦ by
  ext n
  refine hf (funext fun i ↦ ?_)
  simpa using congr(coeff n ($h i))

/-- Changing coefficients sends multiplication by a scalar to multiplication by its image. -/
@[simp]
theorem map_smul_eq_smul_map (f : R →+* S) (r : R) (φ : R⟦X⟧) :
    map f (r • φ) = f r • map f φ := by
  simp only [smul_eq_C_mul, map_mul, map_C]

/-- Changing coefficients by an equivalence and then by its inverse restores the series. -/
@[simp]
theorem map_symm_map (σ : R ≃+* S) (f : R⟦X⟧) :
    map (σ.symm : S →+* R) (map (σ : R →+* S) f) = f := by
  ext
  simp

/-- Inverse changes of coefficients also cancel in the opposite order. -/
@[simp]
theorem map_map_symm (σ : R ≃+* S) (f : S⟦X⟧) :
    map (σ : R →+* S) (map (σ.symm : S →+* R) f) = f := by
  simpa only [RingEquiv.symm_symm] using map_symm_map σ.symm f

/-- An isomorphism of coefficient semirings induces an isomorphism of power series semirings. -/
noncomputable def mapEquiv (σ : R ≃+* S) : R⟦X⟧ ≃+* S⟦X⟧ :=
  RingEquiv.ofRingHom (map (σ : R →+* S)) (map (σ.symm : S →+* R))
    (RingHom.ext (map_map_symm σ)) (RingHom.ext (map_symm_map σ))

@[simp]
theorem mapEquiv_apply (σ : R ≃+* S) (f : R⟦X⟧) : mapEquiv σ f = map (σ : R →+* S) f :=
  RingEquiv.ofRingHom_apply ..

@[simp]
theorem mapEquiv_symm_apply (σ : R ≃+* S) (f : S⟦X⟧) :
    (mapEquiv σ).symm f = map (σ.symm : S →+* R) f :=
  RingEquiv.ofRingHom_symm_apply ..

section AlgHom

variable {A R S T : Type*} [CommSemiring A] [Semiring R] [Semiring S] [Semiring T] [Algebra A R]
  [Algebra A S] [Algebra A T]

/-- The change of coefficients along the identity is the identity. -/
@[simp]
theorem mapAlgHom_id : mapAlgHom (AlgHom.id A R) = AlgHom.id A R⟦X⟧ :=
  AlgHom.ext fun p => by
    rw [mapAlgHom_apply, AlgHom.id_toRingHom, map_id, id_eq, AlgHom.id_apply]

/-- The change of coefficients along a composite is the composite of the changes of coefficients. -/
theorem mapAlgHom_comp (g : S →ₐ[A] T) (f : R →ₐ[A] S) :
    mapAlgHom (g.comp f) = (mapAlgHom g).comp (mapAlgHom f) :=
  AlgHom.ext fun p => by
    simp only [mapAlgHom_apply, AlgHom.comp_apply, AlgHom.comp_toRingHom, map_comp,
      RingHom.comp_apply]

/-- A series over `A` with coefficients extended to an `A`-algebra `S` and then mapped along an
`A`-algebra homomorphism `S →ₐ[A] T` is the same series with coefficients extended to `T`. -/
@[simp]
theorem map_map_algebraMap (f : S →ₐ[A] T) (φ : A⟦X⟧) :
    map (f : S →+* T) (map (algebraMap A S) φ) = map (algebraMap A T) φ := by
  rw [← RingHom.comp_apply, ← map_comp, f.comp_algebraMap]

end AlgHom

end Map

section OneSubX

variable {R : Type*} [CommRing R]

/-- If `b d + a (d + 1) = a d + c (d + 1)` for every integer `d`, and `a` and `b` vanish at
`d₀ - 1`, then the series of `a`, `b` and `c` starting in degree `d₀` satisfy
`(1 - X) H_a = H_c - X H_b`. This is the identity of Hilbert series obtained from exact sequences
`0 → K_d → M_d → M_{d+1} → C_{d+1} → 0`. -/
theorem mk_mul_one_sub_X_eq {a b c : ℤ → R} {d₀ : ℤ}
    (h : ∀ d, b d + a (d + 1) = a d + c (d + 1)) (ha : a (d₀ - 1) = 0) (hb : b (d₀ - 1) = 0) :
    mk (fun n : ℕ ↦ a (d₀ + n)) * (1 - X) =
      mk (fun n : ℕ ↦ c (d₀ + n)) - X * mk (fun n : ℕ ↦ b (d₀ + n)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub]
  rcases n with _ | n
  · have h₀ := h (d₀ - 1)
    rw [sub_add_cancel, ha, hb] at h₀
    simp only [coeff_zero_mul_X, coeff_zero_X_mul, coeff_mk, Nat.cast_zero, add_zero]
    linear_combination h₀
  · have hn := h (d₀ + n)
    simp only [coeff_succ_mul_X, coeff_succ_X_mul, coeff_mk, Nat.cast_succ, ← add_assoc]
    linear_combination hn

end OneSubX

section FirstDifference

variable {R : Type*} [Ring R]

/-- Relate the generating function of successive differences to the original
series, retaining the constant term even for an unnormalized sequence. -/
theorem X_mul_mk_sub_succ (a : ℕ → R) :
    X * mk (fun n ↦ a n - a (n + 1)) = C (a 0) + (X - 1) * mk a := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_X_mul]

end FirstDifference

section Coeff

variable {R : Type*} [Semiring R]

/-- Power series over a semiring of characteristic zero have characteristic zero, since the
constant embedding `C` is injective. -/
instance [CharZero R] : CharZero R⟦X⟧ :=
  charZero_of_injective_ringHom C_injective

/-- A numeral that is invertible in the coefficients is invertible in the power series, with inverse
the constant series of its inverse. -/
noncomputable instance invertibleOfNat (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)] :
    Invertible (ofNat(n) : R⟦X⟧) :=
  (Invertible.map (C : R →+* R⟦X⟧) ofNat(n)).copy _ (map_ofNat C n).symm

/-- The inverse of a numeral in the power series is the constant series of its inverse. -/
@[simp]
theorem invOf_ofNat (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)] :
    ⅟(ofNat(n) : R⟦X⟧) = C ⅟(ofNat(n) : R) := (rfl)

/-- For `k ≠ 0`, the `Xᵏ`-coefficient of `f * g` splits into the two end terms `f₀ * gₖ` and
`fₖ * g₀` and the terms `fᵢ * g_{k - i}` with `0 < i < k`. -/
theorem coeff_mul_of_ne_zero (f g : R⟦X⟧) {k : ℕ} (hk : k ≠ 0) :
    coeff k (f * g) = constantCoeff f * coeff k g + coeff k f * constantCoeff g +
      ∑ i ∈ Finset.Ioo 0 k, coeff i f * coeff (k - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Nat.pos_of_ne_zero hk), ← Finset.Ico_add_one_left_eq_Ioo]
  simp [add_right_comm]

/-- The `Xⁿ⁺¹`-coefficient of `f * g`, with the term `f₀ * gₙ₊₁` of the constant coefficient of
`f` split off: it is `f₀ * gₙ₊₁ + Σ_{j ≤ n} fₙ₊₁₋ⱼ * gⱼ`. -/
theorem coeff_succ_mul_eq_add_sum (f g : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (f * g) = coeff 0 f * coeff (n + 1) g +
      ∑ j ∈ Finset.range (n + 1), coeff (n + 1 - j) f * coeff j g := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff j f * coeff i g),
    Finset.sum_range_succ, Nat.sub_self, add_comm]

noncomputable section LowerConvolution

/-- The finite part of a Cauchy product whose second coefficient has index strictly below `n`. -/
def lowerConvolution (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) : R :=
  ∑ m ∈ Finset.range n, coeff (n - m) a * c m

/-- The range-sum formula defining the strictly lower convolution. -/
theorem lowerConvolution_eq_sum (a : R⟦X⟧) (c : ℕ → R) (n : ℕ) :
    lowerConvolution a c n = ∑ m ∈ Finset.range n, coeff (n - m) a * c m := by
  rfl

/-- The lower convolution depends only on entries of the coefficient sequence below `n`. -/
theorem lowerConvolution_congr {a : R⟦X⟧} {c d : ℕ → R} {n : ℕ}
    (h : ∀ m < n, c m = d m) : lowerConvolution a c n = lowerConvolution a d n := by
  apply Finset.sum_congr rfl
  intro m hm
  rw [h m (Finset.mem_range.mp hm)]

/-- The lower convolution at index zero is empty. -/
@[simp]
theorem lowerConvolution_zero (a : R⟦X⟧) (c : ℕ → R) : lowerConvolution a c 0 = 0 := by
  simp [lowerConvolution]

/-- At index one the lower convolution has its single possible term. -/
@[simp]
theorem lowerConvolution_one (a : R⟦X⟧) (c : ℕ → R) :
    lowerConvolution a c 1 = coeff 1 a * c 0 := by
  simp [lowerConvolution]

/-- Split a product coefficient into its constant first-factor term and strictly lower terms. -/
theorem coeff_mul_eq_coeff_zero_mul_add_lowerConvolution (a f : R⟦X⟧) (n : ℕ) :
    coeff n (a * f) = coeff 0 a * coeff n f + lowerConvolution a (fun m ↦ coeff m f) n := by
  cases n with
  | zero => simp [lowerConvolution_eq_sum]
  | succ n => simpa only [lowerConvolution_eq_sum] using coeff_succ_mul_eq_add_sum a f n

end LowerConvolution

/-- If the right factor has zero constant term, the term with `k = n` drops out of the
Cauchy product. -/
theorem coeff_mul_of_constantCoeff_eq_zero_right (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ Finset.range n, coeff k f * coeff (n - k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp [hg]

/-- The coefficients of a product `f * mk g` with `g 0 = 0`, indexed by the exponent `j` of the
factor `mk g`: the term `j = 0` of the convolution vanishes. -/
theorem coeff_mul_mk_of_apply_zero {g : ℕ → R} (hg : g 0 = 0) (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * PowerSeries.mk g) = ∑ j ∈ Finset.Icc 1 n, coeff (n - j) f * g j := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot n.succ_pos]
  simp only [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, Prod.swap_prod_mk, coeff_mk,
    hg, mul_zero, zero_add]

/-- If the coefficients of `f` through degree `k` are nonnegative, so is the coefficient of
degree `k` in every natural power of `f`. -/
theorem coeff_pow_nonneg [Preorder R] [AddLeftMono R] [ZeroLEOneClass R] [PosMulMono R]
    {f : R⟦X⟧} (n k : ℕ) (h : ∀ i ≤ k, 0 ≤ coeff i f) : 0 ≤ coeff k (f ^ n) := by
  induction n generalizing k with
  | zero => simp [coeff_one, apply_ite, zero_le_one]
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun ij hij ↦ mul_nonneg
      (ih _ fun i hi ↦ h i (hi.trans (Finset.HasAntidiagonal.antidiagonal.fst_le hij)))
      (h _ (Finset.HasAntidiagonal.antidiagonal.snd_le hij))

/-- A power series whose coefficients vanish from `d₀` on is a polynomial of degree less than `d₀`
(the zero polynomial if `d₀ = 0`). -/
theorem exists_degree_lt_coe_eq (f : R⟦X⟧) {d₀ : ℕ} (h : ∀ d ≥ d₀, coeff d f = 0) :
    ∃ p : Polynomial R, p.degree < d₀ ∧ (p : R⟦X⟧) = f := by
  refine ⟨trunc d₀ f, degree_trunc_lt _ _, ?_⟩
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hd
  · rfl
  · exact (h d (not_lt.1 hd)).symm

/-- `PowerSeries.mk` is additive in the coefficient sequence. -/
@[simp]
theorem mk_add (f g : ℕ → R) : (mk fun n ↦ f n + g n) = mk f + mk g := by
  ext n
  simp

/-- Multiplying `mk f` by a constant `c` multiplies each coefficient on the left by `c`. -/
theorem C_mul_mk (c : R) (f : ℕ → R) : C c * mk f = mk fun n ↦ c * f n := by
  ext n
  simp

/-- If a multiplicative map `c` to a power series ring sends `r` to a constant `a`, the coefficients
of `c (r ^ m * x)` are `a ^ m` times those of `c x`. -/
theorem coeff_apply_pow_mul {M G : Type*} [Monoid M] [FunLike G M R⟦X⟧]
    [MonoidHomClass G M R⟦X⟧] {c : G} {r : M} {a : R} (hr : c r = C a) (m k : ℕ) (x : M) :
    coeff k (c (r ^ m * x)) = a ^ m * coeff k (c x) := by
  rw [map_mul, map_pow, hr, ← map_pow, coeff_C_mul]

/-- For any monoid-valued function `v`, multiplication by `X ^ k` moves the coefficient
of degree `n` to degree `n + k` and multiplies its weighted value on the right by `c ^ k`. -/
theorem apply_coeff_X_pow_mul_mul_pow {S : Type*} [Semiring S]
    {M : Type*} [Monoid M] (f : S⟦X⟧) (v : S → M) (c : M) (k n : ℕ) :
    v ((X ^ k * f).coeff (n + k)) * c ^ (n + k) = v (f.coeff n) * c ^ n * c ^ k := by
  rw [coeff_X_pow_mul, pow_add, mul_assoc]

end Coeff

section CoeffRing

variable {R : Type*} [Ring R]

/-- Coefficient of `(-X) ^ n * f` at degree `k`. -/
theorem coeff_neg_X_pow_mul (k n : ℕ) (f : R⟦X⟧) :
    coeff k ((-X : R⟦X⟧) ^ n * f) = (-1) ^ n * if n ≤ k then coeff (k - n) f else 0 := by
  rw [neg_eq_neg_one_mul, (Commute.one_left (X : R⟦X⟧)).neg_left.mul_pow, mul_assoc,
    ← map_one C, ← map_neg, ← map_pow, coeff_C_mul, coeff_X_pow_mul']

end CoeffRing

/-- Rewriting `algebraMap R[X] R⟦X⟧` as the canonical polynomial-to-power-series coercion. -/
@[simp]
theorem algebraMap_polynomial_powerSeries {R : Type*} [CommSemiring R] (p : Polynomial R) :
    algebraMap (Polynomial R) R⟦X⟧ p = (p : R⟦X⟧) := by
  simp [PowerSeries.algebraMap_apply']

section AlgebraMap

variable {A S T : Type*} [CommSemiring A] [CommSemiring S] [CommSemiring T] [Algebra A S]
  [Algebra A T]

/-- The structure map `A⟦X⟧ → S⟦X⟧` of an `A`-algebra `S` sends the variable to the variable. -/
@[simp]
theorem algebraMap_X : algebraMap A⟦X⟧ S⟦X⟧ X = X := by
  rw [algebraMap_apply'', map_X]

/-- The structure map `A⟦X⟧ → S⟦X⟧` of an `A`-algebra `S` is the structure map of `S` on constant
series. -/
@[simp]
theorem algebraMap_C (a : A) : algebraMap A⟦X⟧ S⟦X⟧ (C a) = C (algebraMap A S a) := by
  rw [algebraMap_apply'', map_C]

/-- The variable of `A⟦X⟧` acts on `S⟦X⟧` as multiplication by the variable of `S⟦X⟧`. -/
theorem X_smul_eq_X_mul (f : S⟦X⟧) : (X : A⟦X⟧) • f = X * f := by
  rw [Algebra.smul_def, algebraMap_X]

/-- A constant series of `A⟦X⟧` acts on the constant series of `S⟦X⟧` through the action of `A` on
`S`. -/
@[simp]
theorem C_smul_C (a : A) (s : S) : (C a : A⟦X⟧) • (C s : S⟦X⟧) = C (a • s) := by
  rw [Algebra.smul_def, algebraMap_C, ← map_mul, ← Algebra.smul_def]

/-- A homomorphism of `A⟦X⟧`-algebras between power series rings fixes the variable. -/
@[simp]
theorem algHom_X (f : S⟦X⟧ →ₐ[A⟦X⟧] T⟦X⟧) : f X = X := by
  simpa using f.commutes X

/-- An `A`-linear map acts on the coefficients of `x g`, for a constant `x` and a power series `g`
over `A`, through its value at `x`. -/
theorem _root_.LinearMap.map_coeff_C_mul_map_algebraMap {A S T : Type*} [CommSemiring A]
    [Semiring S] [Semiring T] [Algebra A S] [Algebra A T] (φ : S →ₗ[A] T) (x : S) (g : A⟦X⟧)
    (n : ℕ) :
    φ (coeff n (C x * map (algebraMap A S) g)) = coeff n (C (φ x) * map (algebraMap A T) g) := by
  simp only [coeff_C_mul, coeff_map, LinearMap.map_mul_algebraMap]

end AlgebraMap

/-- Over a nontrivial commutative ring `R`, the power series `R⟦X⟧` are not finite as an
`R`-module: the monomials `X ^ n` are linearly independent. This is the power-series analogue of
`Polynomial.not_finite`. -/
theorem not_finite {R : Type*} [CommRing R] [Nontrivial R] : ¬ Module.Finite R R⟦X⟧ := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _
    ((Polynomial.basisMonomials R).linearIndependent.map'
      (Polynomial.coeToPowerSeries.algHom R).toLinearMap
      (LinearMap.ker_eq_bot.mpr (Polynomial.coe_injective R)))

end PowerSeries

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A polynomial of degree less than `s`, viewed as a power series, has zero coefficients from
`s` on. -/
theorem coeff_coe_eq_zero_of_degree_lt {s : ℕ} {p : Polynomial R} {m : ℕ} (hp : p.degree < s)
    (hm : s ≤ m) : (p : PowerSeries R).coeff m = 0 := by
  rw [coeff_coe]
  exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hm))

/-- A finite sum of polynomials, viewed as a power series, is the sum of the polynomials viewed as
power series. -/
@[simp, norm_cast]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) :=
  map_sum coeToPowerSeries.ringHom f s

/-- The power series of the polynomial `(1 - X ^ N) ^ k` is `(1 - X ^ N) ^ k`. The simp lemma
applies before `Polynomial.coe_pow`, which leaves the coercion of `1 - X ^ N`. -/
@[simp↓]
theorem coe_one_sub_X_pow_pow {R : Type*} [Ring R] (N k : ℕ) :
    (((1 - X ^ N : R[X]) ^ k : R[X]) : R⟦X⟧) = (1 - PowerSeries.X ^ N) ^ k := by
  rw [← coeToPowerSeries.ringHom_apply, map_pow, map_sub]
  simp

/-- A polynomial acts on a power series by multiplication with the polynomial viewed as a power
series. -/
@[simp]
theorem smul_eq_coe_mul {R : Type*} [CommSemiring R] (p : R[X]) (φ : R⟦X⟧) :
    p • φ = (p : R⟦X⟧) * φ := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id,
    id_eq]

/-- The image in `A⟦X⟧` of a composite polynomial `f.comp g` is `f`, with coefficients mapped
into `A⟦X⟧` by `PowerSeries.C`, evaluated at the image of `g`. -/
theorem coe_comp {A : Type*} [CommSemiring A] (f g : A[X]) :
    ((f.comp g : A[X]) : A⟦X⟧) = (f.map PowerSeries.C).eval (g : A⟦X⟧) := by
  rw [eval_map, ← coeToPowerSeries.ringHom_apply, comp, hom_eval₂]
  congr 1
  ext; simp

/-- Over a ring without zero divisors, a nonzero polynomial is a nonzerodivisor in the power series
ring. -/
theorem isRegular_coe_of_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R] {p : R[X]} (hp : p ≠ 0) :
    IsRegular (p : R⟦X⟧) :=
  IsRegular.of_ne_zero' (by rwa [Ne, coe_eq_zero_iff])

/-- Multiplying both polynomials by `c` multiplies the residual `a - f * b` by `c`. -/
theorem coe_mul_sub_mul_coe_mul {S : Type*} [CommRing S] (c a b : S[X]) (f : S⟦X⟧) :
    ((c * a : S[X]) : S⟦X⟧) - f * ((c * b : S[X]) : S⟦X⟧) = c * ((a : S⟦X⟧) - f * b) := by
  rw [coe_mul, coe_mul, mul_left_comm f, mul_sub]

/-- Let `φ` be an injective ring map out of `R⟦X⟧` for which `φ X` has an inverse `t`. If a
polynomial `P`, evaluated at `t`, is the image of a power series `B`, then `P` and `B` have the same
constant coefficient. In geometric terms, a regular function on the projective line takes the same
value at `0` and at `∞`. -/
theorem eval_zero_eq_constantCoeff_of_eval₂_eq {R E : Type*} [CommRing R] [CommRing E]
    {φ : R⟦X⟧ →+* E} (hφ : Function.Injective φ) {t : E} (ht : t * φ PowerSeries.X = 1)
    {P : R[X]} {B : R⟦X⟧} (h : P.eval₂ (φ.comp PowerSeries.C) t = φ B) :
    P.eval 0 = PowerSeries.constantCoeff B := by
  let _ : Invertible t := .mk (φ PowerSeries.X) (mul_comm t _ ▸ ht) ht
  -- The reversed polynomial is `X ^ n * B`, where `n` is the degree of `P`.
  have key : (P.reverse : R⟦X⟧) = PowerSeries.X ^ P.natDegree * B := by
    have hrev := eval₂_reverse_mul_pow (φ.comp PowerSeries.C) t P
    rw [show ⅟t = φ PowerSeries.X from invOf_eq_right_inv ht] at hrev
    refine hφ ?_
    rw [← eval₂_C_X_eq_coe, hom_eval₂, map_mul, ← h, ← hrev, map_pow, mul_left_comm, ← mul_pow,
      mul_comm _ t, ht, one_pow, mul_one]
  have := congrArg (PowerSeries.coeff P.natDegree) key
  rw [PowerSeries.coeff_X_pow_mul'] at this
  simpa [coeff_reverse, coeff_zero_eq_eval_zero] using this

end Polynomial

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- The coefficient of `X^k` in `f q`, for a polynomial `q` of degree at most `n`, is
`∑_{l ≤ n} c_{k-l} q_l`, with `c_j = 0` for `j < 0`. -/
theorem coeff_mul_coe_eq_sum_coeffZ {n : ℕ} {q : Polynomial R} (f : PowerSeries R)
    (hq : q.natDegree ≤ n) (k : ℕ) :
    coeff k (f * (q : PowerSeries R)) =
      ∑ l ∈ Finset.range (n + 1), coeffZ f ((k : ℤ) - l) * q.coeff l := by
  conv_lhs => rw [q.as_sum_range' (n + 1) (by omega)]
  rw [Polynomial.coe_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  push_cast
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs with hl
  · rw [← coeffZ_natCast, Nat.cast_sub hl]
  · rw [coeffZ_of_neg f (by omega), zero_mul]

end PowerSeries
