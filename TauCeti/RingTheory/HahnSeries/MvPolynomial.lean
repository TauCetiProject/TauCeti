/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.MonoidAlgebra
import TauCeti.RingTheory.HahnSeries.Bilinear

/-!
# Hahn series over a multivariate polynomial ring

A family of Hahn series over `R` indexed by the exponents `m : σ →₀ ℕ` is summable exactly when
its members are the coefficients, at the monomials `xᵐ`, of one Hahn series over `MvPolynomial σ R`
(`HahnSeries.summableFamilyEquivAddMonoidAlgebra`). This file gives two uses of this correspondence.

* The formal sum of the family is the value of the Hahn series at `x = 1`, taken coefficientwise.
* Reading a Hahn series over `MvPolynomial σ R` as a power series in `σ` over `R⟦Γ⟧` is an
  injective ring homomorphism, whose range consists of the power series with a summable family of
  coefficients.

So the power series over `R⟦Γ⟧` whose coefficients are summable form a semiring, and a ring when
`R` is a commutative ring. Setting all variables to `1` is a ring homomorphism on it.

In particular a polynomial whose coefficients are mapped to `R⟦Γ⟧` is read as a Hahn series over
`MvPolynomial σ R` by `AddMonoidAlgebra.toHahnSeries`.

## Main definitions

* `HahnSeries.toMvPowerSeriesOfMvPolynomial`: the ring homomorphism from `(MvPolynomial σ R)⟦Γ⟧` to
  `MvPowerSeries σ R⟦Γ⟧` exchanging the two kinds of coefficients.

## Main results

* `HahnSeries.SummableFamily.mapRingHom_eval_one_summableFamilyEquivAddMonoidAlgebra`: the formal
  sum of a summable family is the value at `1` of the corresponding Hahn series.
* `HahnSeries.toMvPowerSeriesOfMvPolynomial_injective` and
  `HahnSeries.mem_rangeS_toMvPowerSeriesOfMvPolynomial`: injectivity and range of the exchange map.
* `MvPolynomial.toMvPowerSeriesOfMvPolynomial_toHahnSeries`: exchanging the coefficients of a
  polynomial twice gives back the polynomial, with its coefficients mapped to `R⟦Γ⟧`.
-/

public section

open scoped MvPolynomial

namespace HahnSeries

variable {Γ R σ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommSemiring R]

/-- The formal sum of a summable family indexed by `σ →₀ ℕ` is obtained from the corresponding
Hahn series over `MvPolynomial σ R` by setting all variables to `1`. -/
@[simp]
theorem SummableFamily.mapRingHom_eval_one_summableFamilyEquivAddMonoidAlgebra
    (s : SummableFamily Γ R (σ →₀ ℕ)) :
    mapRingHom (MvPolynomial.eval 1) (summableFamilyEquivAddMonoidAlgebra s) = s.hsum := by
  ext g
  rw [coeff_mapRingHom, MvPolynomial.eval_eq,
    SummableFamily.coeff_hsum_eq_sum_of_subset
      (t := MvPolynomial.support ((summableFamilyEquivAddMonoidAlgebra s).coeff g))
      fun m hm ↦ by simpa using hm]
  simp

/-- The function underlying `toMvPowerSeriesOfMvPolynomial`. It is separate so that the ring
homomorphism laws are proved from `coeff_coeff_exchange` alone. -/
private noncomputable def exchange (x : (MvPolynomial σ R)⟦Γ⟧) : MvPowerSeries σ R⟦Γ⟧ :=
  fun m ↦ summableFamilyEquivAddMonoidAlgebra.symm x m

private theorem coeff_coeff_exchange (x : (MvPolynomial σ R)⟦Γ⟧) (m : σ →₀ ℕ) (g : Γ) :
    (MvPowerSeries.coeff m (exchange x)).coeff g = (x.coeff g).coeff m :=
  -- `MvPowerSeries.coeff m` evaluates a power series, a function on exponents, at `m`
  coeff_summableFamilyEquivAddMonoidAlgebra_symm_apply x m g

/-- The coefficients of a product, computed over the supports of the two polynomial series. -/
private theorem coeff_coeff_exchange_mul (x y : (MvPolynomial σ R)⟦Γ⟧) (a b : σ →₀ ℕ) (g : Γ) :
    (MvPowerSeries.coeff a (exchange x) * MvPowerSeries.coeff b (exchange y)).coeff g =
      ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support g,
        (x.coeff ij.1).coeff a * (y.coeff ij.2).coeff b := by
  have h := congr(($(HahnModule.convolutionAddMonoidHom_map_map (R := R) AddMonoidHom.mul
    (MvPolynomial.coeffAddMonoidHom a) (MvPolynomial.coeffAddMonoidHom b) (HahnModule.of R x)
    (HahnModule.of R y))).coeff g)
  have hcoeff (z : (MvPolynomial σ R)⟦Γ⟧) (c : σ →₀ ℕ) :
      MvPowerSeries.coeff c (exchange z) = z.map (MvPolynomial.coeffAddMonoidHom c) := by
    ext i
    simp [coeff_coeff_exchange]
  rw [hcoeff, hcoeff, coeff_mul]
  simpa [HahnModule.coeff_convolutionAddMonoidHom] using h

/-- Reading a Hahn series over `MvPolynomial σ R` as a power series in the variables `σ` over
`R⟦Γ⟧`, by exchanging the two kinds of coefficients. -/
noncomputable def toMvPowerSeriesOfMvPolynomial :
    (MvPolynomial σ R)⟦Γ⟧ →+* MvPowerSeries σ R⟦Γ⟧ where
  toFun := exchange
  map_zero' := by ext; simp [coeff_coeff_exchange]
  map_one' := by
    classical
    ext m g
    rw [coeff_coeff_exchange, MvPowerSeries.coeff_one, coeff_one]
    split_ifs <;> simp_all [MvPolynomial.coeff_one, coeff_one]
  map_add' x y := by ext; simp [coeff_coeff_exchange]
  map_mul' x y := by
    classical
    ext m g
    rw [coeff_coeff_exchange, coeff_mul, MvPolynomial.coeff_sum, MvPowerSeries.coeff_mul, coeff_sum]
    simp only [coeff_coeff_exchange_mul, MvPolynomial.coeff_mul]
    exact Finset.sum_comm

@[simp]
theorem coeff_coeff_toMvPowerSeriesOfMvPolynomial (x : (MvPolynomial σ R)⟦Γ⟧) (m : σ →₀ ℕ)
    (g : Γ) :
    (MvPowerSeries.coeff m (toMvPowerSeriesOfMvPolynomial x)).coeff g = (x.coeff g).coeff m :=
  coeff_coeff_exchange x m g

/-- The coefficients of the power series of a summable family are the members of the family. -/
@[simp]
theorem SummableFamily.coeff_toMvPowerSeriesOfMvPolynomial_summableFamilyEquivAddMonoidAlgebra
    (s : SummableFamily Γ R (σ →₀ ℕ)) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (toMvPowerSeriesOfMvPolynomial (summableFamilyEquivAddMonoidAlgebra s)) =
      s m := by
  ext g
  simp

/-- A constant Hahn series `p` over `MvPolynomial σ R` is read as the polynomial `p`, its
coefficients being regarded as constant Hahn series. -/
@[simp]
theorem _root_.MvPolynomial.toMvPowerSeriesOfMvPolynomial_single_zero (p : MvPolynomial σ R) :
    toMvPowerSeriesOfMvPolynomial (single (0 : Γ) p) =
      (p.map (C : R →+* R⟦Γ⟧) : MvPowerSeries σ R⟦Γ⟧) := by
  classical
  ext m g
  rw [coeff_coeff_toMvPowerSeriesOfMvPolynomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  simp only [C_apply, coeff_single]
  split_ifs <;> simp

/-- A Hahn series over `R`, regarded as a Hahn series of constant polynomials, is read as a
constant power series. -/
@[simp]
theorem toMvPowerSeriesOfMvPolynomial_mapRingHom_C (x : R⟦Γ⟧) :
    toMvPowerSeriesOfMvPolynomial (mapRingHom MvPolynomial.C x) =
      (MvPowerSeries.C x : MvPowerSeries σ R⟦Γ⟧) := by
  classical
  ext m g
  rw [coeff_coeff_toMvPowerSeriesOfMvPolynomial, coeff_mapRingHom, MvPolynomial.coeff_C,
    MvPowerSeries.coeff_C]
  split_ifs <;> simp_all

/-- A Hahn series over `MvPolynomial σ R` is determined by the power series it is read as. -/
theorem toMvPowerSeriesOfMvPolynomial_injective :
    Function.Injective (toMvPowerSeriesOfMvPolynomial :
      (MvPolynomial σ R)⟦Γ⟧ →+* MvPowerSeries σ R⟦Γ⟧) := fun x y h ↦ by
  ext g m
  rw [← coeff_coeff_toMvPowerSeriesOfMvPolynomial, h, coeff_coeff_toMvPowerSeriesOfMvPolynomial]

/-- A power series over `R⟦Γ⟧` comes from a Hahn series over `MvPolynomial σ R` exactly when its
coefficients form a summable family. -/
theorem mem_rangeS_toMvPowerSeriesOfMvPolynomial {y : MvPowerSeries σ R⟦Γ⟧} :
    y ∈ (toMvPowerSeriesOfMvPolynomial : (MvPolynomial σ R)⟦Γ⟧ →+* _).rangeS ↔
      ∃ s : SummableFamily Γ R (σ →₀ ℕ), ∀ m, s m = MvPowerSeries.coeff m y := by
  rw [RingHom.mem_rangeS, summableFamilyEquivAddMonoidAlgebra.surjective.exists]
  simp only [MvPowerSeries.ext_iff,
    SummableFamily.coeff_toMvPowerSeriesOfMvPolynomial_summableFamilyEquivAddMonoidAlgebra]

end HahnSeries

open HahnSeries

variable {Γ R S σ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

namespace MvPolynomial

variable [CommSemiring R] [CommSemiring S] (f : S →+* R⟦Γ⟧)

@[simp]
theorem toHahnSeries_C (r : S) :
    AddMonoidAlgebra.toHahnSeries f (C r : MvPolynomial σ S) = mapRingHom C (f r) := by
  classical
  ext g m
  rw [AddMonoidAlgebra.coeff_coeff_toHahnSeries, coeff_mapRingHom, coeff_C, coeff_C]
  split_ifs <;> simp

@[simp]
theorem toHahnSeries_X (i : σ) :
    AddMonoidAlgebra.toHahnSeries f (X i : MvPolynomial σ S) = single 0 (X i) := by
  classical
  ext g m
  rw [AddMonoidAlgebra.coeff_coeff_toHahnSeries, coeff_X, HahnSeries.coeff_single]
  split_ifs <;> simp_all [coeff_X]

/-- Exchanging the coefficients of a polynomial twice gives back the polynomial, regarded as a power
series, with its coefficients mapped to `R⟦Γ⟧`. -/
@[simp]
theorem toMvPowerSeriesOfMvPolynomial_toHahnSeries (p : MvPolynomial σ S) :
    toMvPowerSeriesOfMvPolynomial (AddMonoidAlgebra.toHahnSeries f p) =
      MvPowerSeries.map f (p : MvPowerSeries σ S) := by
  ext m g
  simp

/-- The substitution `Xₛ ↦ X ^ eₛ` commutes with reading polynomials as Hahn series of
polynomials. -/
theorem mapRingHom_aeval_X_pow_comp_toHahnSeries (e : σ → ℕ) :
    (mapRingHom (aeval fun s ↦ (Polynomial.X : Polynomial R) ^ e s : _ →ₐ[R] _).toRingHom).comp
        (AddMonoidAlgebra.toHahnSeries f) =
      (AddMonoidAlgebra.toHahnSeries f).comp
        (aeval fun s ↦ (Polynomial.X : Polynomial S) ^ e s : _ →ₐ[S] _).toRingHom :=
  ringHom_ext (fun r ↦ by ext; simp) fun i ↦ by simp

end MvPolynomial
