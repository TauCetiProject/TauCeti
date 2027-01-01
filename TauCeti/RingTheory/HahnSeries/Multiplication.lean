/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.CharP.Algebra

/-!
# Powers of Hahn series and compatibility with coefficient scalars

Over a reduced semiring, taking a power raises the leading coefficient to that power. Over a
reduced semiring that is also nontrivial, taking a power multiplies `orderTop`. Here `orderTop`
takes the value `⊤` on the zero series, so the `orderTop` formula holds for the zero series too.
Nontriviality is needed for the zeroth power: over the trivial semiring `1 = 0`, so the series
`1` has `orderTop` equal to `⊤` rather than `0`. These formulas detect whether a leading pole term
can be cancelled by a power.

The `orderTop` formula allows semiring coefficients; Mathlib's `HahnSeries.addVal` requires
coefficients in a domain that is a ring, so its `AddValuation.map_pow` does not cover this
generality.

The formulas are `HahnSeries.leadingCoeff_pow` and `HahnSeries.orderTop_pow`, both
simplification lemmas, companions of Mathlib's `HahnSeries.order_pow`. Mathlib's
`HahnSeries.order_pow`, `HahnSeries.leadingCoeff_mul` and `HahnSeries.orderTop_mul` assume no zero
divisors; for powers it suffices that the coefficients are reduced, and, for `orderTop`, that
they form a nontrivial semiring. Over a commutative semiring without zero divisors, the leading
coefficient of a finite product is the product of the leading coefficients
(`HahnSeries.leadingCoeff_prod`), and, if the semiring is nontrivial, the `orderTop` of the product
is the sum of the `orderTop`s (`HahnSeries.orderTop_prod`). Over a semiring without zero divisors,
the leading coefficient is a monoid-with-zero hom
`HahnSeries.leadingCoeffHom : HahnSeries Γ R →*₀ R`, the analogue of
`Polynomial.leadingCoeffHom`; on units it gives the leading coefficient of a unit as a unit of `R`
(via `Units.map`).

This file also records that coefficientwise scalar multiplication associates and commutes with
multiplication of Hahn series (`TauCeti.hahnSeries_isScalarTower` and
`TauCeti.hahnSeries_smulCommClass`), for any scalars acting on the coefficients compatibly with
their multiplication, following Mathlib's `MonoidAlgebra.isScalarTower_self` and
`MonoidAlgebra.smulCommClass_self`. Mathlib provides this for the action of Hahn series on Hahn
modules, and for commutative scalars through the algebra structure; but the default algebra
structure on Laurent series `R⸨X⸩` comes from `R⟦X⟧` and is not definitionally the
coefficientwise one. For instance, the `R⸨X⸩`-module structure on `R`-derivations of `R⸨X⸩`
needs `TauCeti.hahnSeries_smulCommClass` for the coefficientwise action of `R`, while
`TauCeti.hahnSeries_isScalarTower` moves that action across products:
`r • (x * y) = (r • x) * y`.

Finally, `HahnModule.of_symm_smul'` reads the coefficientwise action of `R` on `HahnModule Γ R V`
through `HahnModule.of`, for the action instance underlying the `R`-module structure.
`HahnModule.ofLinearEquiv` bundles this coefficient-preserving comparison as an `R`-linear
equivalence, `HahnModule.coeffLinearMap` is the coefficient at a fixed exponent as an `R`-linear
map on `HahnModule Γ R V`, `HahnModule.singleLinearMap` is the module-valued monomial of a fixed
exponent as an `R`-linear map `V → HahnModule Γ R V`, and `HahnModule.of_single_smul` moves a
coefficient scalar out of a module-valued monomial. The lemmas
`HahnModule.coeff_smul_single_zero` and `HahnModule.single_smul_single_zero` describe the
convolution action of a scalar series on a constant module-valued series, coefficientwise and on
monomials, `HahnModule.single_smul_single` extends the latter to all module-valued monomials, and
`HahnModule.single_neg_smul_single_smul` records that the monomials `t ^ a` and `t ^ (-a)` act
inversely.

If `x` is supported at nonnegative exponents, the coefficient of `x * y` at `a` only depends on
the coefficients of `y` at exponents at most `a` (`HahnSeries.coeff_mul_eq_of_forall_le`).
Over an ordered group of exponents, the coefficient of `x * y` at `a` is the sum with finite
support `∑ᶠ b, x_b y_{a - b}` (`HahnSeries.coeff_mul_eq_finsum`).
`HahnSeries.coeff_mul_add_of_forall_le` computes the coefficient of a product at the sum of lower
bounds for the supports of the factors: it is the product of the coefficients at those bounds.
The sum of the lower bounds bounds the support of the product
(`HahnSeries.add_le_of_mem_support_mul`), and for powers `HahnSeries.nsmul_le_of_mem_support_pow`
and `HahnSeries.coeff_pow_nsmul_of_forall_le` give the corresponding bound and coefficient.
`HahnSeries.zero_le_orderTop_single` and `HahnSeries.zero_le_orderTop_one` record that monomials
of nonnegative exponent, and in particular the constant `1`, have nonnegative order.
`HahnSeries.prod_single` computes finite products of monomials.
`HahnSeries.commute_C_iff` characterizes when a Hahn series commutes with a constant series `C c`:
each coefficient commutes with `c`. The constant series embed a commutative algebra `A` into its
Hahn series, as algebras over any base ring of `A` (`HahnSeries.isScalarTower_toAlgHom_injective`).
Over coefficients of characteristic zero, Hahn series have characteristic zero
(`HahnSeries.charZero`), since the constant series embed the coefficients; this is a theorem rather
than an instance, to avoid a second `ℚ`-algebra structure on `ℚ⸨X⸩`. In the same way Hahn series
inherit the characteristic of their coefficients (`HahnSeries.charP`) and their characteristic
exponent (`HahnSeries.expChar`). A natural number that is invertible in the coefficients is
invertible in the Hahn series (`HahnSeries.invertibleOfNat` for numerals,
`HahnSeries.invertibleNatCast`), with the constant series of its inverse as inverse
(`HahnSeries.invOf_ofNat`, `HahnSeries.invOf_natCast`).
-/

public section

namespace TauCeti

section Scalar

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [NonUnitalNonAssocSemiring R] [DistribSMul S R]

/-- Coefficientwise scalar multiplication associates with multiplication of Hahn series. -/
instance hahnSeries_isScalarTower [IsScalarTower S R R] :
    IsScalarTower S (HahnSeries Γ R) (HahnSeries Γ R) where
  smul_assoc s x y := by
    ext a
    rw [smul_eq_mul, smul_eq_mul,
      HahnSeries.coeff_mul_left' x.isPWO_support (HahnSeries.support_smul_subset s x)]
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_mul, Finset.smul_sum, smul_mul_assoc]

/-- Coefficientwise scalar multiplication commutes with multiplication of Hahn series. -/
instance hahnSeries_smulCommClass [SMulCommClass S R R] :
    SMulCommClass S (HahnSeries Γ R) (HahnSeries Γ R) where
  smul_comm s x y := by
    ext a
    rw [smul_eq_mul, smul_eq_mul,
      HahnSeries.coeff_mul_right' y.isPWO_support (HahnSeries.support_smul_subset s y)]
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_mul, Finset.smul_sum, mul_smul_comm]

end Scalar

end TauCeti

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Semiring R] [IsReduced R]

/-- Over a reduced semiring, the leading coefficient of a power is the power of the leading
coefficient. -/
@[simp]
theorem leadingCoeff_pow (x : HahnSeries Γ R) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx]
    have h : x.leadingCoeff ^ (n + 1) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hx)
    rw [pow_succ, leadingCoeff_mul_of_ne_zero (by rwa [ih, ← pow_succ]), ih, pow_succ]

/-- Over a nontrivial reduced semiring, `orderTop` of a power is the corresponding multiple of
`orderTop`. This includes the zero series, whose `orderTop` is `⊤`. -/
@[simp]
theorem orderTop_pow [Nontrivial R] (x : HahnSeries Γ R) (n : ℕ) :
    (x ^ n).orderTop = n • x.orderTop := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, succ_nsmul]
    have h : x.leadingCoeff ^ (n + 1) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hx)
    rw [pow_succ, orderTop_mul_of_ne_zero (by rwa [leadingCoeff_pow, ← pow_succ]), ih,
      succ_nsmul]

/-- Over a commutative semiring without zero divisors, the leading coefficient of a finite
product is the product of the leading coefficients. -/
@[simp]
theorem leadingCoeff_prod {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] (s : Finset ι)
    (f : ι → HahnSeries Γ R) :
    (∏ i ∈ s, f i).leadingCoeff = ∏ i ∈ s, (f i).leadingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, leadingCoeff_mul, ih]

/-- Over a nontrivial commutative semiring without zero divisors, the `orderTop` of a finite
product is the sum of the `orderTop`s. -/
@[simp]
theorem orderTop_prod {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) :
    (∏ i ∈ s, f i).orderTop = ∑ i ∈ s, (f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, orderTop_mul, ih]

/-- The leading coefficient of a Hahn series, as a monoid-with-zero hom. -/
noncomputable def leadingCoeffHom {R : Type*} [Semiring R] [NoZeroDivisors R] :
    HahnSeries Γ R →*₀ R where
  toFun := leadingCoeff
  map_zero' := leadingCoeff_zero
  map_one' := leadingCoeff_one
  map_mul' x y := leadingCoeff_mul x y

@[simp]
theorem leadingCoeffHom_apply {R : Type*} [Semiring R] [NoZeroDivisors R] (x : HahnSeries Γ R) :
    leadingCoeffHom x = x.leadingCoeff :=
  (rfl)

end HahnSeries

namespace HahnModule

/-- The coefficientwise scalar action underlying the `R`-module structure, read through `of`.
Mathlib's `HahnModule.of_symm_smul` is stated for a different, though propositionally equal,
scalar action instance, so it does not rewrite this one. -/
@[simp]
theorem of_symm_smul' {Γ R V : Type*} [PartialOrder Γ] [Monoid R] [AddMonoid V]
    [DistribMulAction R V] (r : R) (x : HahnModule Γ R V) :
    (of R).symm (r • x) = r • (of R).symm x :=
  rfl

/-- The coefficient-preserving comparison between Hahn series and Hahn modules, linear for the
coefficientwise action of `R`. -/
noncomputable def ofLinearEquiv (R : Type*) {Γ V : Type*} [PartialOrder Γ] [Semiring R]
    [AddCommMonoid V] [Module R V] : HahnSeries Γ V ≃ₗ[R] HahnModule Γ R V where
  __ := of R
  map_add' := of_add
  map_smul' r f := (of R).symm.injective <| by simp

@[simp]
theorem ofLinearEquiv_apply {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V]
    [Module R V] (f : HahnSeries Γ V) : ofLinearEquiv R f = of R f := (rfl)

@[simp]
theorem ofLinearEquiv_symm_apply {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V]
    [Module R V] (f : HahnModule Γ R V) : (ofLinearEquiv R).symm f = (of R).symm f := (rfl)

/-- The coefficient at `g` of an element of `HahnModule Γ R V`, as an `R`-linear map. -/
noncomputable def coeffLinearMap {Γ : Type*} [PartialOrder Γ] (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] (g : Γ) : HahnModule Γ R V →ₗ[R] V :=
  HahnSeries.coeff.linearMap g ∘ₗ (ofLinearEquiv R).symm.toLinearMap

@[simp]
theorem coeffLinearMap_apply {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V]
    [Module R V] (g : Γ) (x : HahnModule Γ R V) :
    coeffLinearMap R V g x = ((of R).symm x).coeff g := by
  simp [coeffLinearMap]

/-- The module-valued monomial of exponent `g`, as an `R`-linear map in its coefficient. This is
`HahnSeries.single.linearMap` with values in `HahnModule Γ R V`. -/
noncomputable def singleLinearMap {Γ : Type*} [PartialOrder Γ] (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] (g : Γ) : V →ₗ[R] HahnModule Γ R V :=
  (ofLinearEquiv R).toLinearMap ∘ₗ HahnSeries.single.linearMap g

@[simp]
theorem singleLinearMap_apply {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V]
    [Module R V] (g : Γ) (v : V) : singleLinearMap R V g v = of R (HahnSeries.single g v) := by
  simp [singleLinearMap, HahnSeries.single.addMonoidHom]

/-- A coefficient scalar can be moved out of a vector-valued monomial. -/
theorem of_single_smul {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V]
    [Module R V] (g : Γ) (r : R) (v : V) :
    of R (HahnSeries.single g (r • v)) = r • of R (HahnSeries.single g v) := by
  apply HahnModule.ext
  funext h
  by_cases hh : h = g <;> simp [hh]

open HahnSeries

variable {Γ R V : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
  [IsOrderedCancelAddMonoid Γ]

/-- Applying a linear map coefficientwise commutes with the convolution action of a scalar
Hahn series. -/
theorem map_smul_linearMap {W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (f : V →ₗ[R] W) (c : HahnSeries Γ R) (x : HahnModule Γ R V) :
    of R (((of R).symm (c • x)).map f) = c • of R (((of R).symm x).map f) := by
  have hs : ((of R).symm (of R (((of R).symm x).map f))).support ⊆ ((of R).symm x).support :=
    HahnSeries.support_map_subset _ (f : ZeroHom V W)
  ext a
  rw [coeff_smul_right ((of R).symm x).isPWO_support hs]
  simp [coeff_smul, map_sum]

/-- Multiplying a constant module-valued series by a scalar series multiplies each coefficient
by the constant vector. -/
@[simp]
theorem coeff_smul_single_zero [Zero R] [AddCommMonoid V] [SMulWithZero R V]
    (f : HahnSeries Γ R) (v : V) (g : Γ) :
    ((of R).symm (f • of R (single 0 v))).coeff g = f.coeff g • v := by
  classical
  rw [coeff_smul_right (Set.isPWO_singleton 0) (by simpa using support_single_subset),
    Finset.sum_eq_single (g, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_vaddAntidiagonal, Set.mem_singleton_iff, vadd_eq_add] at hij
    obtain ⟨-, rfl, rfl⟩ := hij
    simp at hne
  · intro h
    have hg : f.coeff g = 0 := by simpa [Finset.mem_vaddAntidiagonal] using h
    simp [hg]

/-- Multiplying by the monomials `t ^ a` and then `t ^ (-a)` is the identity. -/
@[simp]
theorem single_neg_smul_single_smul {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ]
    [IsOrderedAddMonoid Γ] [Semiring R] [AddCommMonoid V] [Module R V] (a : Γ)
    (x : HahnModule Γ R V) : single (-a) (1 : R) • single a (1 : R) • x = x := by
  rw [← mul_smul, single_mul_single, neg_add_cancel, one_mul, single_zero_one, one_smul]

/-- A scalar monomial times a constant vector series is a vector-valued monomial. -/
@[simp]
theorem single_smul_single_zero [Zero R] [AddCommMonoid V] [SMulWithZero R V]
    (g : Γ) (r : R) (v : V) :
    single g r • of R (single 0 v) = of R (single g (r • v)) := by
  apply HahnModule.ext
  funext h
  by_cases hh : h = g <;> simp [hh]

/-- A scalar monomial times a vector-valued monomial is a vector-valued monomial. -/
theorem single_smul_single [Semiring R] [AddCommMonoid V] [Module R V] (g a : Γ) (r : R)
    (v : V) : single g r • of R (single a v) = of R (single (g + a) (r • v)) := by
  have hv : of R (single a v) = single a (1 : R) • of R (single 0 v) := by simp
  rw [hv, smul_smul]
  simp

end HahnModule

namespace HahnSeries

section OrderTop

variable {Γ R : Type*} [Zero Γ] [PartialOrder Γ] [Zero R]

/-- A monomial of nonnegative exponent has nonnegative order. -/
theorem zero_le_orderTop_single {a : Γ} (ha : 0 ≤ a) (r : R) : 0 ≤ (single a r).orderTop :=
  (WithTop.coe_le_coe.2 ha).trans orderTop_single_le

/-- The constant `1` has nonnegative order. -/
theorem zero_le_orderTop_one [One R] : 0 ≤ (1 : HahnSeries Γ R).orderTop :=
  zero_le_orderTop_single le_rfl 1

/-- The constant series `1` is supported at nonnegative exponents. -/
theorem support_one_subset_Ici_zero [One R] :
    (1 : HahnSeries Γ R).support ⊆ Set.Ici 0 := by
  rw [← single_zero_one]
  exact support_single_subset.trans (by simp)

end OrderTop

/-- Hahn series over coefficients of characteristic `p` have characteristic `p`, since the constant
series embed the coefficients. -/
instance charP {Γ R : Type*} [Zero Γ] [PartialOrder Γ] [AddCommMonoidWithOne R] (p : ℕ)
    [CharP R p] : CharP (HahnSeries Γ R) p where
  cast_eq_zero_iff n := by
    rw [← single_zero_natCast, single_eq_zero_iff, CharP.cast_eq_zero_iff R p]

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- If `x` is supported at exponents at least `a` and `y` at exponents at least `b`, then the
coefficient of `x * y` at `a + b` is the product of the coefficients at `a` and `b`. -/
theorem coeff_mul_add_of_forall_le [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R}
    {a b : Γ} (hx : ∀ i ∈ x.support, a ≤ i) (hy : ∀ j ∈ y.support, b ≤ j) :
    (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun ij hij hne => (hne ?_).elim) fun hab => ?_
  · obtain ⟨hi, hj, hsum⟩ := Finset.mem_antidiagonal.mp hij
    obtain ⟨rfl, rfl⟩ := (add_eq_add_iff_eq_and_eq (hx _ hi) (hy _ hj)).1 hsum.symm
    rfl
  · by_contra h
    exact hab (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩)

/-- **Locality of products**: if `x` is supported at nonnegative exponents, the coefficient of
`x * y` at `a` only depends on the coefficients of `y` at exponents at most `a`. -/
theorem coeff_mul_eq_of_forall_le [NonUnitalNonAssocSemiring R] {x y y' : HahnSeries Γ R}
    {a : Γ} (hx : ∀ i ∈ x.support, 0 ≤ i) (h : ∀ j ≤ a, y.coeff j = y'.coeff j) :
    (x * y).coeff a = (x * y').coeff a := by
  have hs := y.isPWO_support.union y'.isPWO_support
  rw [coeff_mul_right' hs Set.subset_union_left, coeff_mul_right' hs Set.subset_union_right]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  obtain ⟨hi, -, hsum⟩ := Finset.mem_antidiagonal.mp hij
  rw [h _ (hsum ▸ le_add_of_nonneg_left (hx _ hi))]

/-- Over an ordered additive group of exponents, the coefficient of a product is the convolution
of the coefficients, written as a sum with finite support over a single exponent. -/
theorem coeff_mul_eq_finsum {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    [NonUnitalNonAssocSemiring R] (x y : HahnSeries G R) (a : G) :
    (x * y).coeff a = ∑ᶠ b, x.coeff b * y.coeff (a - b) := by
  classical
  rw [coeff_mul, finsum_eq_sum_of_support_subset (s :=
    (Finset.antidiagonal x.isPWO_support y.isPWO_support a).image Prod.fst)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← (Finset.mem_antidiagonal.mp hij).2.2, add_sub_cancel_left]
    · intro p hp q hq h
      have hp' := (Finset.mem_antidiagonal.mp hp).2.2
      have hq' := (Finset.mem_antidiagonal.mp hq).2.2
      exact Prod.ext h (by rw [← add_right_inj p.1, hp', h, hq'])
  · intro b hb
    rw [Function.mem_support] at hb
    rw [Finset.coe_image]
    exact ⟨(b, a - b), Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hb, right_ne_zero_of_mul hb, add_sub_cancel b a⟩, rfl⟩

/-- If `x` is supported at exponents at least `a` and `y` at exponents at least `b`, then `x * y`
is supported at exponents at least `a + b`. -/
theorem add_le_of_mem_support_mul [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R} {a b : Γ}
    (hx : ∀ i ∈ x.support, a ≤ i) (hy : ∀ j ∈ y.support, b ≤ j) :
    ∀ k ∈ (x * y).support, a + b ≤ k := fun _ hk => by
  obtain ⟨i, hi, j, hj, rfl⟩ := Set.mem_add.mp (support_mul_subset hk)
  exact add_le_add (hx i hi) (hy j hj)

/-- The product of series supported at nonnegative exponents is supported at nonnegative
exponents. -/
theorem support_mul_subset_Ici_zero [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R}
    (hx : x.support ⊆ Set.Ici 0) (hy : y.support ⊆ Set.Ici 0) :
    (x * y).support ⊆ Set.Ici 0 := fun k hk ↦ by
  simpa using add_le_of_mem_support_mul (a := 0) (b := 0) (fun i hi ↦ hx hi)
    (fun j hj ↦ hy hj) k hk

/-- If `x` is supported at exponents at least `a`, then `x ^ n` is supported at exponents at
least `n • a`. -/
theorem nsmul_le_of_mem_support_pow [Semiring R] {x : HahnSeries Γ R} {a : Γ}
    (hx : ∀ i ∈ x.support, a ≤ i) (n : ℕ) : ∀ i ∈ (x ^ n).support, n • a ≤ i := by
  induction n with
  | zero =>
    intro i hi
    rw [pow_zero, ← single_zero_one] at hi
    rw [zero_nsmul, Set.mem_singleton_iff.mp (support_single_subset hi)]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact add_le_of_mem_support_mul ih hx

/-- If `x` is supported at exponents at least `a`, then the coefficient of `x ^ n` at `n • a` is
the `n`-th power of the coefficient of `x` at `a`. -/
theorem coeff_pow_nsmul_of_forall_le [Semiring R] {x : HahnSeries Γ R} {a : Γ}
    (hx : ∀ i ∈ x.support, a ≤ i) (n : ℕ) : (x ^ n).coeff (n • a) = x.coeff a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul, coeff_mul_add_of_forall_le (nsmul_le_of_mem_support_pow hx n) hx,
      ih, pow_succ]

/-- Two Hahn series commute if each coefficient of one commutes with each coefficient of
the other. -/
theorem commute_of_coeff_commute [NonUnitalNonAssocSemiring R] (x y : HahnSeries Γ R)
    (h : ∀ i j, Commute (x.coeff i) (y.coeff j)) : Commute x y := by
  ext n
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ ↦ Finset.swap_mem_antidiagonal.symm)
    fun ij _ ↦ (h ij.1 ij.2).eq

/-- A monomial with coefficient one commutes with every Hahn series. -/
theorem commute_single_one [NonAssocSemiring R] (x : HahnSeries Γ R) (a : Γ) :
    Commute x (single a 1) := by
  classical
  apply x.commute_of_coeff_commute
  intro i j
  by_cases h : j = a <;> simp [h]

/-- A Hahn series commutes with the constant series `C c` exactly when each of its coefficients
commutes with `c`. -/
theorem commute_C_iff [NonAssocSemiring R] {x : HahnSeries Γ R} {c : R} :
    Commute x (C c) ↔ ∀ g, Commute (x.coeff g) c := by
  simp only [commute_iff_eq, HahnSeries.ext_iff, funext_iff, C_apply, coeff_mul_single_zero,
    coeff_single_zero_mul]

/-- The constant series embed `A` into its Hahn series, as algebras over any base ring of `A`. -/
theorem isScalarTower_toAlgHom_injective (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] :
    Function.Injective (IsScalarTower.toAlgHom R A (HahnSeries Γ A)) := by
  rw [IsScalarTower.coe_toAlgHom', ← C_eq_algebraMap]
  exact C_injective

/-- Hahn series over coefficients of characteristic zero have characteristic zero, since the
constant series `C` embed the coefficients.

This is not an instance: over a field of characteristic zero, such as Laurent series `ℚ⸨X⸩`,
`DivisionRing.toRatAlgebra` would then give a second `ℚ`-algebra structure, not definitionally
equal to Mathlib's `HahnSeries.powerSeriesAlgebra`. -/
theorem charZero [NonAssocSemiring R] [CharZero R] : CharZero (HahnSeries Γ R) :=
  ⟨fun m n h ↦ Nat.cast_injective (R := R) <| C_injective (Γ := Γ) <| by
    rwa [map_natCast, map_natCast]⟩

/-- Hahn series over coefficients of characteristic exponent `p` have characteristic exponent `p`,
since the constant series `C` embed the coefficients. -/
instance expChar [NonAssocSemiring R] (p : ℕ) [ExpChar R p] : ExpChar (HahnSeries Γ R) p :=
  expChar_of_injective_ringHom (f := C) C_injective p

/-- A numeral that is invertible in the coefficients is invertible in the Hahn series, with inverse
the constant series of its inverse. -/
noncomputable instance invertibleOfNat [NonAssocSemiring R] (n : ℕ) [n.AtLeastTwo]
    [Invertible (ofNat(n) : R)] : Invertible (ofNat(n) : HahnSeries Γ R) :=
  (Invertible.map (C : R →+* HahnSeries Γ R) ofNat(n)).copy _ (map_ofNat C n).symm

/-- The inverse of a numeral in the Hahn series is the constant series of its inverse. -/
@[simp]
theorem invOf_ofNat [NonAssocSemiring R] (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : R)] :
    ⅟(ofNat(n) : HahnSeries Γ R) = C ⅟(ofNat(n) : R) := (rfl)

/-- A natural number that is invertible in the coefficients is invertible in the Hahn series, with
inverse the constant series of its inverse. -/
noncomputable instance invertibleNatCast [NonAssocSemiring R] (n : ℕ) [Invertible (n : R)] :
    Invertible (n : HahnSeries Γ R) :=
  (Invertible.map (C : R →+* HahnSeries Γ R) (n : R)).copy _ (map_natCast C n).symm

/-- The inverse of a natural number in the Hahn series is the constant series of its inverse. -/
@[simp]
theorem invOf_natCast [NonAssocSemiring R] (n : ℕ) [Invertible (n : R)] :
    ⅟(n : HahnSeries Γ R) = C ⅟(n : R) := (rfl)

/-- A product of monomials is the monomial of the sum of the exponents and the product of the
coefficients. -/
@[simp]
theorem prod_single [CommSemiring R] {ι : Type*} (s : Finset ι) (a : ι → Γ) (r : ι → R) :
    ∏ i ∈ s, single (a i) (r i) = single (∑ i ∈ s, a i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, Finset.sum_insert hi, ih]

end HahnSeries
