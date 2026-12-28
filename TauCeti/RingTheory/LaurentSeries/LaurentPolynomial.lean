/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.RingTheory.LaurentSeries.Convergence
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent polynomials as Laurent series

Over any semiring, a Laurent polynomial is a Laurent series with finitely many nonzero
coefficients. This file defines the ring homomorphism
`LaurentPolynomial.toLaurentSeries : R[T;T⁻¹] →+* R⸨X⸩` sending `T` to `X`, and shows that it
preserves coefficients, so in particular it is injective. When `R` is commutative, this map gives
`R⸨X⸩` its canonical `R[T;T⁻¹]`-algebra structure. The resulting algebra towers make the two
routes from polynomials to Laurent series agree: through power series and through Laurent
polynomials. The image of the Laurent-polynomial map is exactly the Laurent series of finite
support, its intersection with the power series is the polynomials, and the order of a nonzero
image is the least exponent in the Laurent polynomial's support.

For a Laurent series `f`, `LaurentSeries.trunc N f` retains the terms of exponent strictly less
than `N`. These Laurent polynomials converge to `f` as `N` tends to infinity. Consequently,
Laurent polynomials are dense in the Laurent-series field for its valuation topology.

The inclusion commutes with the formal derivatives `LaurentPolynomial.derivative` and
`LaurentSeries.derivative`, so the derivative of Laurent series restricts to that of Laurent
polynomials.

## Main definitions

* `LaurentPolynomial.toLaurentSeries`: the inclusion of Laurent polynomials into Laurent series.
* `LaurentSeries.algebraLaurentPolynomial`: the induced Laurent-polynomial algebra structure.
* `LaurentPolynomial.toLaurentSeriesAlgHom`: the inclusion as a map of algebras over a base of
  the coefficients, for the coefficientwise algebra structure of Laurent series.
* `TauCeti.laurentPolynomialUnitOrderHom`: the order of a unit of `R[T;T⁻¹]`, if `R` has no zero
  divisors.

## Main results

* `LaurentPolynomial.toLaurentSeries_T`: `Tⁿ` is sent to `Xⁿ`, for every integer `n`.
* `LaurentPolynomial.coeff_toLaurentSeries`: the inclusion preserves coefficients.
* `LaurentPolynomial.toLaurentSeries_injective`: the inclusion is injective.
* `LaurentPolynomial.toLaurentSeries_toLaurent`: the polynomial embedding commutes with the
  inclusions into Laurent polynomials and power series.
* `LaurentPolynomial.toLaurentSeriesAlgHom_comp_toLaurentAlg`: the same for the homomorphisms of
  algebras over a base of the coefficients.
* `LaurentPolynomial.mem_range_toLaurentSeries_iff`: the image consists exactly of the
  finite-support Laurent series.
* `LaurentPolynomial.toLaurentSeries_mem_range_ofPowerSeries_iff`: Laurent polynomials and power
  series intersect in the polynomials.
* `TauCeti.ker_laurentPolynomialUnitOrderHom`: the units of `R[T;T⁻¹]` of order zero are the
  units of `R[X]`, if `R` has no zero divisors.
* `LaurentPolynomial.toLaurentSeries_derivative`: the inclusion commutes with differentiation.
* `LaurentSeries.finite_support_truncLT`: strict truncation of a Laurent series has finite support.
* `LaurentSeries.trunc`: truncation of a Laurent series above a given integer exponent.
* `LaurentSeries.trunc_eq_sum_Ico`: the finite monomial expansion of a truncation.
* `LaurentSeries.tendsto_toLaurentSeries_trunc`: the truncations converge to the original series.
* `LaurentPolynomial.denseRange_toLaurentSeries`: Laurent polynomials are dense in Laurent series.
* `LaurentSeries.valuation_sub_toLaurentSeries_trunc_le`: the valuation bound on truncation errors.
* `TauCeti.LaurentSeries.continuousLinearMap_ext_single`: continuous linear maps into a Hausdorff
  module are determined by their values on monomials.
* `TauCeti.LaurentSeries.algHom_eq_of_continuous_of_single_one_eq`,
  `TauCeti.LaurentSeries.continuousAlgHom_ext_single_one`: continuous `K`-algebra homomorphisms
  into a Hausdorff `K`-algebra are determined by their value on `X = single 1 1`.
-/

public section

open scoped LaurentPolynomial LaurentSeries Polynomial

namespace LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The multiplicative family of Laurent-series monomials with coefficient one. -/
private noncomputable def monomialHom : Multiplicative ℤ →* R⸨X⸩ where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := by simp
  map_mul' := by intros; simp

private theorem commute_C_monomialHom (r : R) (n : Multiplicative ℤ) :
    Commute (HahnSeries.C r) (monomialHom n) := by
  simp [Commute, SemiconjBy, monomialHom, HahnSeries.C_apply]

/-- The inclusion of Laurent polynomials into Laurent series, sending `T` to `X`. -/
noncomputable def toLaurentSeries : R[T;T⁻¹] →+* R⸨X⸩ :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C monomialHom commute_C_monomialHom

/-- `Tⁿ` is sent to `Xⁿ`, for every integer `n`. -/
@[simp]
theorem toLaurentSeries_T (n : ℤ) : toLaurentSeries (T n : R[T;T⁻¹]) = HahnSeries.single n 1 := by
  rw [T, toLaurentSeries, AddMonoidAlgebra.liftNCRingHom_single]
  simp [monomialHom]

/-- The monomial `a Tⁿ` is sent to `a Xⁿ`. -/
theorem toLaurentSeries_single (n : ℤ) (a : R) :
    toLaurentSeries (AddMonoidAlgebra.single n a : R[T;T⁻¹]) = HahnSeries.single n a := by
  rw [toLaurentSeries, AddMonoidAlgebra.liftNCRingHom_single]
  simp [monomialHom, HahnSeries.C_apply]

/-- Constants are sent to constants. -/
@[simp]
theorem toLaurentSeries_C (r : R) : toLaurentSeries (C r) = HahnSeries.C r := by
  rw [← single_eq_C, toLaurentSeries, AddMonoidAlgebra.liftNCRingHom_single]
  simp [monomialHom]

/-- The inclusion of a polynomial into Laurent series agrees with first viewing it as a Laurent
polynomial. -/
@[simp]
theorem toLaurentSeries_toLaurent (p : R[X]) :
    toLaurentSeries (Polynomial.toLaurent p) =
      ((p : PowerSeries R) : LaurentSeries R) := by
  have h : (toLaurentSeries (R := R)).comp Polynomial.toLaurent =
      (HahnSeries.ofPowerSeries ℤ R).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp
  exact DFunLike.congr_fun h p

/-- The inclusion of Laurent polynomials into Laurent series preserves coefficients. -/
@[simp]
theorem coeff_toLaurentSeries (p : R[T;T⁻¹]) (n : ℤ) :
    (toLaurentSeries p).coeff n = p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m r =>
    rw [map_mul, toLaurentSeries_T, toLaurentSeries_C, ← single_eq_C_mul_T]
    simp [-single_eq_C_mul_T, HahnSeries.C_apply, HahnSeries.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The inclusion of Laurent polynomials into Laurent series is injective. -/
theorem toLaurentSeries_injective : Function.Injective (toLaurentSeries (R := R)) :=
  fun p q h ↦ LaurentPolynomial.ext fun n ↦ by
    rw [← coeff_toLaurentSeries, h, coeff_toLaurentSeries]

/-- The support of a Laurent polynomial viewed as a Laurent series is its finite support. -/
@[simp]
theorem support_toLaurentSeries (p : R[T;T⁻¹]) :
    (toLaurentSeries p).support = p.coeff.support := by
  ext n
  simp [HahnSeries.mem_support]

/-- A Laurent series is the image of a Laurent polynomial exactly when it has finite support. -/
theorem mem_range_toLaurentSeries_iff (f : R⸨X⸩) :
    f ∈ Set.range (toLaurentSeries (R := R)) ↔ f.support.Finite := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [support_toLaurentSeries]
    exact p.coeff.support.finite_toSet
  · intro hf
    let p : R[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f.coeff hf)
    refine ⟨p, ?_⟩
    ext n
    rw [coeff_toLaurentSeries]
    exact congrFun Finsupp.ofSupportFinite_coe n

/-- A Laurent polynomial is a power series exactly when it is a polynomial: inside `R⸨X⸩`, the
Laurent polynomials and the power series intersect in the polynomials. -/
theorem toLaurentSeries_mem_range_ofPowerSeries_iff {p : R[T;T⁻¹]} :
    toLaurentSeries p ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔
      p ∈ Set.range Polynomial.toLaurent := by
  rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff, Set.mem_range,
    TauCeti.exists_toLaurent_eq_iff]
  simp only [coeff_toLaurentSeries]

/-- The order of a nonzero Laurent polynomial viewed as a Laurent series is the least exponent in
its support. -/
theorem order_toLaurentSeries (p : R[T;T⁻¹]) (hp : p ≠ 0) :
    (toLaurentSeries p).order = p.coeff.support.min'
      (Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_injective.ne hp)) := by
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_toLaurentSeries]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  · apply Finset.min'_le
    rw [Finsupp.mem_support_iff, ← coeff_toLaurentSeries]
    apply HahnSeries.coeff_order_eq_zero.not.mpr
    intro h
    apply hp
    apply toLaurentSeries_injective
    simpa using h

section Algebra

attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type*) [CommSemiring k] [Algebra k R]

/-- The inclusion `R[T;T⁻¹] → R⸨X⸩` as a `k`-algebra map, for a `k`-algebra `R` and the
coefficientwise `k`-algebra structure `HahnSeries.instAlgebra` of `R⸨X⸩`. -/
noncomputable def toLaurentSeriesAlgHom : R[T;T⁻¹] →ₐ[k] R⸨X⸩ where
  __ := toLaurentSeries
  commutes' a := by
    simp [LaurentPolynomial.algebraMap_apply, HahnSeries.algebraMap_apply]

/-- The `k`-algebra map `toLaurentSeriesAlgHom k` is `toLaurentSeries`. -/
@[simp]
theorem coe_toLaurentSeriesAlgHom : ⇑(toLaurentSeriesAlgHom (R := R) k) = toLaurentSeries :=
  (rfl)

end Algebra

end Semiring

attribute [local instance 1100] HahnSeries.instAlgebra in
/-- The two inclusions of `R[X]` into `R⸨X⸩`, through Laurent polynomials and through power series,
are the same homomorphism of algebras over any base `k` of `R`. -/
theorem toLaurentSeriesAlgHom_comp_toLaurentAlg (k R : Type*) [CommSemiring k] [CommSemiring R]
    [Algebra k R] :
    (toLaurentSeriesAlgHom k).comp ((Polynomial.toLaurentAlg (R := R)).restrictScalars k) =
      (HahnSeries.ofPowerSeriesAlg ℤ k : PowerSeries R →ₐ[k] R⸨X⸩).comp
        ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) :=
  AlgHom.ext fun p ↦ by simp

section Ring

variable {R : Type*} [Ring R]

/-- The inclusion of Laurent polynomials into Laurent series commutes with differentiation. -/
@[simp]
theorem toLaurentSeries_derivative (p : R[T;T⁻¹]) :
    toLaurentSeries (derivative p) = LaurentSeries.derivative R (toLaurentSeries p) := by
  ext n
  simpa using (Int.cast_commute (n + 1) (p.coeff (n + 1))).symm.eq

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Laurent series form an algebra over Laurent polynomials through the finite-support
inclusion. -/
noncomputable instance _root_.LaurentSeries.algebraLaurentPolynomial : Algebra R[T;T⁻¹] R⸨X⸩ :=
  toLaurentSeries.toAlgebra

/-- The algebra map from Laurent polynomials to Laurent series is the finite-support
inclusion. -/
@[simp]
theorem algebraMap_eq_toLaurentSeries (p : R[T;T⁻¹]) :
    algebraMap R[T;T⁻¹] R⸨X⸩ p = toLaurentSeries p := (rfl)

/-- The coefficient ring, Laurent-polynomial ring, and Laurent-series ring form an algebra
tower. -/
instance isScalarTower_laurentSeries : IsScalarTower R R[T;T⁻¹] R⸨X⸩ :=
  .of_algebraMap_smul fun r f ↦ by
    simp [Algebra.smul_def]

/-- The polynomial, Laurent-polynomial, and Laurent-series algebra structures form a tower. -/
instance isScalarTower_polynomial_laurentPolynomial :
    IsScalarTower (Polynomial R) R[T;T⁻¹] (LaurentSeries R) :=
  .of_algebraMap_eq fun p ↦ by simp

end CommSemiring

end LaurentPolynomial

namespace LaurentSeries

/-- Truncating a Laurent series below an integer cutoff gives finite support. -/
theorem finite_support_truncLT {A : Type*} [Zero A] (a : ℤ) (f : A⸨X⸩) :
    (Function.support (HahnSeries.truncLT a f).coeff).Finite := by
  apply (Set.finite_Ico f.order a).subset
  intro n hn
  rw [← HahnSeries.support, HahnSeries.support_truncLT] at hn
  exact ⟨HahnSeries.order_le_of_coeff_ne_zero hn.1, hn.2⟩

open Filter Topology

variable {R : Type*} [Semiring R]

/-- The Laurent polynomial obtained from a Laurent series by retaining the coefficients at
exponents strictly less than `N`. The lower bound on a Laurent series makes this a finite sum. -/
noncomputable def trunc (N : ℤ) : R⸨X⸩ →ₗ[R] R[T;T⁻¹] where
  toFun f := AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (HahnSeries.truncLT N f).coeff (finite_support_truncLT N f)
  map_add' f g := by
    ext n
    simp [HahnSeries.truncLT_add]
  map_smul' r f := by
    ext n
    simp [HahnSeries.truncLT_smul]

/-- The coefficient of a truncation agrees with the original series below the cutoff and vanishes
at and above it. -/
@[simp]
theorem coeff_trunc (N n : ℤ) (f : R⸨X⸩) :
    (trunc N f).coeff n = if n < N then f.coeff n else 0 := by
  simp [trunc, HahnSeries.coeff_truncLT]

/-- Embedding a Laurent-polynomial truncation gives the corresponding strict truncation of the
Hahn series. -/
@[simp]
theorem toLaurentSeries_trunc (N : ℤ) (f : R⸨X⸩) :
    LaurentPolynomial.toLaurentSeries (trunc N f) = HahnSeries.truncLT N f := by
  ext n
  simp only [LaurentPolynomial.coeff_toLaurentSeries, coeff_trunc,
    HahnSeries.coeff_truncLT]

/-- A Laurent truncation is the finite sum of its monomials between the order of the series
and the cutoff. This also holds when the cutoff lies below the order, giving an empty sum. -/
theorem trunc_eq_sum_Ico (N : ℤ) (f : R⸨X⸩) :
    trunc N f = ∑ j ∈ Finset.Ico f.order N, AddMonoidAlgebra.single j (f.coeff j) := by
  classical
  ext n
  rw [coeff_trunc, AddMonoidAlgebra.coeff_sum, sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_Ico]
  by_cases hn : n < N
  · by_cases hl : f.order ≤ n
    · simp [hn, hl]
    · simp [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hl)]
  · simp [hn]

section Ring

variable {A : Type*} [Ring A]

/-- The difference between a Laurent series and its truncation has order at least the cutoff. -/
theorem le_orderTop_sub_toLaurentSeries_trunc (N : ℤ) (f : A⸨X⸩) :
    (N : WithTop ℤ) ≤
      (LaurentPolynomial.toLaurentSeries (trunc N f) - f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  rw [HahnSeries.coeff_sub, LaurentPolynomial.coeff_toLaurentSeries, coeff_trunc,
    ite_eq_left (WithTop.coe_lt_coe.mp hn), sub_self]

end Ring

variable {K : Type*} [Field K]

/-- The Laurent-polynomial truncations of a Laurent series converge to it in the valuation
topology. -/
theorem tendsto_toLaurentSeries_trunc (f : K⸨X⸩) :
    Tendsto (fun N : ℤ ↦ LaurentPolynomial.toLaurentSeries (trunc N f)) atTop (nhds f) := by
  rw [TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  filter_upwards [eventually_ge_atTop D] with N hN
  exact (WithTop.coe_le_coe.mpr hN).trans (le_orderTop_sub_toLaurentSeries_trunc N f)

/-- The truncation error has valuation at most `exp (-a)`. -/
theorem valuation_sub_toLaurentSeries_trunc_le (a : ℤ) (f : K⸨X⸩) :
    Valued.v (f - LaurentPolynomial.toLaurentSeries (trunc a f)) ≤
      WithZero.exp (-a) := by
  rw [valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  simp [hn]

end LaurentSeries

namespace LaurentPolynomial

open Topology

variable {K : Type*} [Field K]

/-- Laurent polynomials are dense in the Laurent-series field for the valuation topology. -/
theorem denseRange_toLaurentSeries :
    DenseRange (toLaurentSeries (R := K) : K[T;T⁻¹] → K⸨X⸩) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro f
  exact mem_closure_of_tendsto (LaurentSeries.tendsto_toLaurentSeries_trunc f) <|
    Filter.Eventually.of_forall fun N ↦ Set.mem_range_self (LaurentSeries.trunc N f)

end LaurentPolynomial

namespace TauCeti

open LaurentPolynomial

variable (R : Type*) [Semiring R] [NoZeroDivisors R]

/-- The order of a unit of `R[T;T⁻¹]`, as a homomorphism to `ℤ`. It is the order of the unit as a
Laurent series, that is, its least exponent. -/
noncomputable def laurentPolynomialUnitOrderHom : R[T;T⁻¹]ˣ →* Multiplicative ℤ :=
  (LaurentSeries.unitOrderHom R).comp
    (Units.map (toLaurentSeries (R := R) : R[T;T⁻¹] →* R⸨X⸩))

variable {R} in
/-- The order of a unit of `R[T;T⁻¹]` is its order as a Laurent series. -/
@[simp]
theorem laurentPolynomialUnitOrderHom_apply (u : R[T;T⁻¹]ˣ) :
    laurentPolynomialUnitOrderHom R u = .ofAdd (toLaurentSeries (u : R[T;T⁻¹])).order := by
  rw [laurentPolynomialUnitOrderHom, MonoidHom.comp_apply, LaurentSeries.unitOrderHom_apply,
    Units.coe_map, MonoidHom.coe_ofClass]

/-- The order of the unit `T` of `R[T;T⁻¹]` is `1`. -/
theorem laurentPolynomialUnitOrderHom_genericUnit [Nontrivial R] :
    laurentPolynomialUnitOrderHom R (genericUnit R) = .ofAdd 1 := by
  rw [laurentPolynomialUnitOrderHom_apply, genericUnit_val, toLaurentSeries_T,
    HahnSeries.order_single one_ne_zero]

/-- If `R` has no zero divisors, then the units of `R[T;T⁻¹]` of order zero are the units of
`R[X]`. -/
theorem ker_laurentPolynomialUnitOrderHom :
    (laurentPolynomialUnitOrderHom R).ker =
      (Units.map (Polynomial.toLaurent (R := R) : R[X] →* R[T;T⁻¹])).range := by
  rw [laurentPolynomialUnitOrderHom, ← MonoidHom.comap_ker, LaurentSeries.ker_unitOrderHom]
  ext u
  rw [Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    -- Both `u` and `u⁻¹` are power series, hence polynomials.
    have hu : HahnSeries.ofPowerSeries ℤ R v = toLaurentSeries u := by
      simpa using congrArg Units.val hv
    have hu' : HahnSeries.ofPowerSeries ℤ R ↑v⁻¹ = toLaurentSeries ↑u⁻¹ := by
      simpa using congrArg (fun x : R⸨X⸩ˣ ↦ (↑x⁻¹ : R⸨X⸩)) hv
    exact exists_units_map_eq_of_mem_range Polynomial.toLaurent_injective
      (toLaurentSeries_mem_range_ofPowerSeries_iff.mp ⟨_, hu⟩)
      (toLaurentSeries_mem_range_ofPowerSeries_iff.mp ⟨_, hu'⟩)
  · rintro ⟨v, rfl⟩
    refine ⟨Units.map (Polynomial.coeToPowerSeries.ringHom (R := R) : R[X] →* PowerSeries R) v,
      Units.ext ?_⟩
    simp [toLaurentSeries_toLaurent]

end TauCeti

namespace TauCeti.LaurentSeries

open HahnSeries

/-- Continuous linear maps from a Laurent-series field to a Hausdorff module are determined by
their values on the monomials with coefficient one. -/
@[ext]
theorem continuousLinearMap_ext_single {K M : Type*} [Field K] [AddCommMonoid M]
    [Module K M] [TopologicalSpace M] [T2Space M] {ℓ m : K⸨X⸩ →L[K] M}
    (h : ∀ n : ℤ, ℓ (single n 1) = m (single n 1)) : ℓ = m := by
  apply DFunLike.ext'
  refine LaurentPolynomial.denseRange_toLaurentSeries.equalizer ℓ.continuous m.continuous ?_
  funext p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [Function.comp_apply, map_add] at *; rw [hp, hq]
  | C_mul_T n r =>
    have hs : (single n r : K⸨X⸩) = r • single n 1 := by
      simpa only [smul_eq_mul, mul_one] using TauCeti.hahnSeries_single_smul n r (1 : K)
    simp only [Function.comp_apply, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single, hs, map_smul, h]

/-- Two continuous `K`-algebra homomorphisms from `K⸨X⸩` to a Hausdorff topological `K`-algebra
that agree on `X = single 1 1` are equal. -/
theorem algHom_eq_of_continuous_of_single_one_eq {K A : Type*} [Field K] [Semiring A]
    [Algebra K A] [TopologicalSpace A] [T2Space A] {φ₁ φ₂ : K⸨X⸩ →ₐ[K] A}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hX : φ₁ (single 1 1) = φ₂ (single 1 1)) : φ₁ = φ₂ := by
  let u : K⸨X⸩ˣ := ⟨single 1 1, single (-1) 1, by simp, by simp⟩
  have hu_zpow (k : ℤ) : ((u ^ k : K⸨X⸩ˣ) : K⸨X⸩) = single k 1 := by
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      simp [u, single_pow]
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      simp [u, single_pow, Int.negSucc_eq]
  have hu_eq : Units.map φ₁.toMonoidHom u = Units.map φ₂.toMonoidHom u := Units.ext hX
  apply DFunLike.ext'
  refine LaurentPolynomial.denseRange_toLaurentSeries.equalizer h₁ h₂ (funext fun p ↦ ?_)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [Function.comp_apply, map_add] at hp hq ⊢
    rw [hp, hq]
  | C_mul_T k c =>
    have hk : φ₁ (single k 1) = φ₂ (single k 1) := by
      have hzk := congrArg (fun v : Aˣ ↦ (v : A)) (congrArg (· ^ k) hu_eq)
      simpa [← map_zpow, hu_zpow] using hzk
    simp only [Function.comp_apply, map_mul, LaurentPolynomial.toLaurentSeries_C,
      LaurentPolynomial.toLaurentSeries_T, ← _root_.LaurentSeries.algebraMap_apply,
      AlgHom.commutes, hk]

/-- Continuous `K`-algebra homomorphisms from `K⸨X⸩` to a Hausdorff topological `K`-algebra are
determined by their value on `X = single 1 1`. -/
@[ext]
theorem continuousAlgHom_ext_single_one {K A : Type*} [Field K] [Semiring A]
    [Algebra K A] [TopologicalSpace A] [T2Space A] {φ₁ φ₂ : K⸨X⸩ →A[K] A}
    (hX : φ₁ (single 1 1) = φ₂ (single 1 1)) : φ₁ = φ₂ :=
  DFunLike.ext _ _ fun x ↦
    AlgHom.congr_fun (algHom_eq_of_continuous_of_single_one_eq φ₁.continuous φ₂.continuous hX) x

end TauCeti.LaurentSeries
