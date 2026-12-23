/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
-- Proof-only: coefficients of a difference of substitutions.
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.Data.Finsupp.Weight

import Mathlib.Tactic.LinearCombination

import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Lowest-degree homogeneous components of powers, products and substitutions

If a series has order at least `p`, the degree-`n * p` homogeneous component of its `n`-th power
is the `n`-th power of its degree-`p` component, and similarly for finite products. This reduces
lowest-degree coefficient computations for powers to homogeneous series, over arbitrary semirings.
As an application, if series `G j` with zero constant coefficient have linear parts spanning
`s x • X x`, a polynomial in the `G j` realizes the coefficient `constantCoeff F * ∏ s x ^ d x` of
`F` times it at a multidegree `d`
(`MvPowerSeries.exists_coeff_mul_aeval_eq_of_mem_span_homogeneousComponent_one`,
adapted from TauCetiProject/TauCeti#49073 by sqrt-of-2, after
`New.CMLattice.leastValLE_zero_of_span` in
`grh/src/New/Derivatives/Sharpness/LeastValuation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`).

The same holds for substitution: if `f` has order at least `p` and the series `a i` have zero
constant coefficient, the degree-`p` component of `f(a)` only depends on the degree-`p` component
of `f` and on the linear parts of the `a i`, into which it is substituted
(`MvPowerSeries.homogeneousComponent_subst_of_le_order`). This is how the lowest-degree term of an
expression such as `f(F(X, Y), Z)`, for a formal group law `F(X, Y) = X + Y + ⋯`, is read off as
the polynomial `f_p(X + Y, Z)`. In finitely many variables the degree-`p` component is a
polynomial (`MvPowerSeries.homogeneousComponentPolynomial`), total-degree truncations decompose as
finite sums of these polynomial components
(`MvPowerSeries.truncTotal_eq_sum_homogeneousComponentPolynomial`) and absorb larger truncations
(`MvPowerSeries.truncTotal_truncTotal_coe`), and the lowest-degree component of `f(a)` is that
polynomial evaluated at the linear parts of the `a i`
(`MvPowerSeries.homogeneousComponent_subst_eq_coe_aeval`). In degree one no order hypothesis is
needed, since a constant term contributes nothing (`MvPowerSeries.homogeneousComponent_one_subst`).
Homogeneous components and total-degree truncations also commute with variable renaming
(`MvPowerSeries.rename_homogeneousComponent`, `MvPowerSeries.rename_homogeneousComponentPolynomial`,
`MvPowerSeries.rename_truncTotal`), and homogeneous components commute with setting variables to
zero (`MvPowerSeries.killCompl_homogeneousComponent`).

Products and powers of close series are close: the order of `x y - x' y'` is bounded through
those of `x - x'` and `y - y'` (`MvPowerSeries.le_order_mul_sub_mul`), and if `x` and `y` have
zero constant coefficient and `x - y` has order at least `n`, then `xᵏ - yᵏ` has order at least
`n + k - 1` (`MvPowerSeries.le_order_pow_sub_pow`). Substitution is Lipschitz for the
order: if every `a i` and `b i` has zero constant coefficient and `a i - b i` has order at least
`n` for all `i`, then `f(a) - f(b)` has order at least `n + k - 1` when `f` has order at least `k`
(`MvPowerSeries.le_order_subst_sub_subst`), and under the same hypotheses, in degrees at most `n`
it agrees with the linear part `∑ᵢ fᵢ • (a i - b i)` of `f` applied to the differences
(`MvPowerSeries.coeff_subst_sub_subst_of_degree_le`).

Perturbing one entry `a s` by a series `e` of order at least `n ≥ 1` changes `f(a)` by `c e`, where
`c` is the coefficient of `Xₛ` in `f`, up to terms of degree greater than `n`
(`MvPowerSeries.le_order_subst_update_add_sub`). For a formal group law this says that
`F(x + e, y) ≡ F(x, y) + e` to lowest order. The proof uses that below degree `n + 1`, multiplying
`e` by a series `q` scales it by the constant coefficient of `q`
(`MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order`).

A series with order at least some `n ≠ 0` has zero constant coefficient
(`MvPowerSeries.constantCoeff_eq_zero_of_le_order`).
A common lower bound on the orders of two series bounds the orders of their sum and difference
(`MvPowerSeries.le_order_add`, `MvPowerSeries.le_order_sub`), and one on finitely many series
bounds the order of their sum (`MvPowerSeries.le_order_sum`). A sequence whose `n`-th and
`(n + 1)`-st terms agree below degree `n` converges: some series agrees with its `n`-th term below
degree `n` for every `n` (`MvPowerSeries.exists_forall_le_order_sub`). Over a ring,
if `f` and `g` have zero constant coefficient and `k ≥ 2`, then the order of `f ^ k - g ^ k` is at
least one more than that of `f - g`, hence strictly larger unless `f = g`, when both differences
are `0` (`MvPowerSeries.order_sub_add_one_le_order_pow_sub_pow`).
The degree-zero component of a series is its constant term
(`MvPowerSeries.homogeneousComponent_zero`), in finitely many variables the degree-one component is
`∑ⱼ cⱼ Xⱼ` with `cⱼ` the coefficient of `Xⱼ` (`MvPowerSeries.homogeneousComponent_one_eq_sum`),
a constant series has no component in positive degree
(`MvPowerSeries.homogeneousComponent_C_of_ne_zero`), the homogeneous components of a product are the
convolutions of those of the factors (`MvPowerSeries.homogeneousComponent_mul`, and
`MvPowerSeries.weightedHomogeneousComponent_mul` for weighted degrees), over a nontrivial semiring
every coordinate variable has order one (`MvPowerSeries.order_X`), and over a nontrivial semiring
without zero divisors `weightedOrder` and `order` multiply by `n` on `n`-th powers
(`MvPowerSeries.weightedOrder_pow`, `MvPowerSeries.order_pow`); over any semiring, the zero
weight assigns `0` to every nonzero series (`MvPowerSeries.weightedOrder_zero_weight`), scaling
weights by `m ≠ 0` scales `weightedOrder` by `m` (`MvPowerSeries.weightedOrder_smul_weight`), and
splitting off zero-weight variables preserves `weightedOrder`
(`MvPowerSeries.weightedOrder_sumAlgEquiv`), while over a commutative semiring `weightedOrder`
transforms naturally under variable renaming (`MvPowerSeries.weightedOrder_renameEquiv`).

For two-variable series with linear coefficients one, the degree-one component is `X + Y`.
Over a ring, vanishing of the constant coefficient then puts the remainder after subtracting
`X + Y` in order at least two. Vanishing on both blocks of a sum of variable types also gives
order at least two (`MvPowerSeries.two_le_order_of_killCompl_sum_eq_zero`), using Mathlib's
`MvPowerSeries.coeff_killCompl`. Over a commutative ring, whatever the constant coefficient of `f`,
the linear part of `f(x, y)` is the sum of the linear parts of `x` and `y` whenever `x` and `y`
have zero constant coefficient (`MvPowerSeries.homogeneousComponent_one_subst_pair`).

For a separate-variable substitution `F(φ(X_1), φ(X_2), …)` with `φ = a X + O(X²)`, the linear
part of `φ(X_i)` is `a X_i` (`PowerSeries.homogeneousComponent_one_toMvPowerSeries`), so the
degree-`p` component of the substitution is `aᵖ` times that of `F` when `p ≤ ord F`
(`MvPowerSeries.homogeneousComponent_subst_toMvPowerSeries`,
`MvPowerSeries.coeff_subst_toMvPowerSeries_of_le_order`). For a tangent coordinate `a = 1` these
components are unchanged
(`MvPowerSeries.homogeneousComponent_subst_toMvPowerSeries_of_coeff_one_eq_one`), and if `a` is
not a zero divisor and `R → S` is injective, the substitution preserves the order
(`MvPowerSeries.order_subst_toMvPowerSeries`).
-/

public section

namespace MvPowerSeries

section AddSub

variable {σ R : Type*} {n : ℕ∞}

/-- A power series has order at least `n` exactly when all its coefficients in total degree
less than `n` vanish. -/
theorem le_order_iff [Semiring R] {f : MvPowerSeries σ R} :
    n ≤ f.order ↔ ∀ d : σ →₀ ℕ, (d.degree : ℕ∞) < n → coeff d f = 0 :=
  ⟨fun h _ hd ↦ coeff_of_lt_order (lt_of_lt_of_le hd h), le_order⟩

/-- A series of order at least some `n ≠ 0` has zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_le_order [Semiring R] {f : MvPowerSeries σ R} (hn : n ≠ 0)
    (h : n ≤ f.order) : constantCoeff f = 0 :=
  one_le_order_iff_constCoeff_eq_zero.mp (h.trans' (Order.one_le_iff_ne_zero.mpr hn))

/-- A lower bound on the orders of two series bounds the order of their sum. -/
theorem le_order_add [Semiring R] {f g : MvPowerSeries σ R} (hf : n ≤ f.order)
    (hg : n ≤ g.order) : n ≤ (f + g).order :=
  (le_min hf hg).trans min_order_le_add

/-- A common lower bound on the orders of finitely many series bounds the order of their sum. -/
theorem le_order_sum [Semiring R] {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, n ≤ (f i).order) : n ≤ (∑ i ∈ s, f i).order :=
  Finset.sum_induction _ (fun g : MvPowerSeries σ R ↦ n ≤ g.order) (fun _ _ ↦ le_order_add)
    (by simp) h

/-- A lower bound on the orders of two series bounds the order of their difference. -/
theorem le_order_sub [Ring R] {f g : MvPowerSeries σ R} (hf : n ≤ f.order)
    (hg : n ≤ g.order) : n ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  exact le_order_add hf (by rwa [order_neg])

/-- **Limits of Cauchy sequences for the order.** If consecutive terms of a sequence of
multivariate power series agree below total degree `n`, then there is a power series agreeing with
its `n`-th term below total degree `n` for every `n`. -/
theorem exists_forall_le_order_sub [Ring R] {f : ℕ → MvPowerSeries σ R}
    (hf : ∀ n : ℕ, (n : ℕ∞) ≤ (f (n + 1) - f n).order) :
    ∃ g : MvPowerSeries σ R, ∀ n : ℕ, (n : ℕ∞) ≤ (g - f n).order := by
  -- later terms agree with the `n`-th one below degree `n`
  have hstab (n k : ℕ) : (n : ℕ∞) ≤ (f (n + k) - f n).order := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show f (n + (k + 1)) - f n = (f (n + k + 1) - f (n + k)) + (f (n + k) - f n) by
        rw [← add_assoc]; abel]
      exact le_order_add ((hf (n + k)).trans' (by exact_mod_cast Nat.le_add_right n k)) ih
  -- the coefficient in degree `|d|` is read off any term of index greater than `|d|`
  let g : MvPowerSeries σ R := fun d ↦ coeff d (f (d.degree + 1))
  have hg (d : σ →₀ ℕ) : coeff d g = coeff d (f (d.degree + 1)) := coeff_apply g d
  refine ⟨g, fun n ↦ nat_le_order fun d hd ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hd
  have h := coeff_of_lt_order ((hstab (d.degree + 1) k).trans_lt'
    (by exact_mod_cast d.degree.lt_succ_self))
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, hg, show d.degree + k + 1 = d.degree + 1 + k by omega, h, sub_self]

end AddSub

section Powers

variable {σ R : Type*} [Semiring R] {f : MvPowerSeries σ R}

/-- Over a nontrivial semiring, every coordinate indeterminate `X i` has order `1`. -/
@[simp]
theorem order_X [Nontrivial R] (i : σ) : (X i : MvPowerSeries σ R).order = 1 := by
  rw [X_def, order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Nat.cast_one]

/-- Over a nontrivial semiring without zero divisors, `weightedOrder` multiplies by `n` on `n`-th
powers. -/
theorem weightedOrder_pow [NoZeroDivisors R] [Nontrivial R] (w : σ → ℕ) (f : MvPowerSeries σ R)
    (n : ℕ) : (f ^ n).weightedOrder w = n • f.weightedOrder w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, weightedOrder_mul, ih, add_nsmul, one_nsmul]

/-- Over a nontrivial semiring without zero divisors, `order` multiplies by `n` on `n`-th powers. -/
theorem order_pow [NoZeroDivisors R] [Nontrivial R] (f : MvPowerSeries σ R) (n : ℕ) :
    (f ^ n).order = n • f.order :=
  weightedOrder_pow _ f n

/-- A variable is its own degree-one homogeneous component. -/
@[simp]
theorem homogeneousComponent_one_X (i : σ) :
    homogeneousComponent 1 (X i : MvPowerSeries σ R) = X i := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X]
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- In finitely many variables, the degree-one homogeneous component of `f` is `∑ⱼ cⱼ Xⱼ`, where
`cⱼ` is the coefficient of `Xⱼ` in `f`. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (f : MvPowerSeries σ R) :
    homogeneousComponent 1 f = ∑ j, C (coeff (Finsupp.single j 1) f) * X j := by
  classical
  refine ext fun d ↦ ?_
  simp only [coeff_homogeneousComponent, map_sum, coeff_C_mul, coeff_X, mul_ite, mul_one,
    mul_zero]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd
    simp [Finsupp.single_left_inj one_ne_zero]
  · refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    have hj : d ≠ Finsupp.single j 1 := by
      rintro rfl
      simp at hd
    simp [hj]

/-- In one variable, the degree-one homogeneous component of `f` is `c X`, where `c` is the
coefficient of `X` in `f`. -/
theorem homogeneousComponent_one_eq_C_mul_X (f : MvPowerSeries Unit R) :
    homogeneousComponent 1 f = C (coeff (Finsupp.single () 1) f) * X () := by
  simpa using homogeneousComponent_one_eq_sum f

/-- A homogeneous component of positive degree has no constant coefficient. -/
@[simp]
theorem constantCoeff_homogeneousComponent {p : ℕ} (hp : p ≠ 0) (f : MvPowerSeries σ R) :
    constantCoeff (homogeneousComponent p f) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_homogeneousComponent, hp.symm]

/-- A series of order at least `n` without degree-`n` component has order at least `n + 1`. -/
theorem succ_le_order_of_homogeneousComponent_eq_zero {n : ℕ} (hn : n ≤ f.order)
    (h : homogeneousComponent n f = 0) : ((n + 1 : ℕ) : ℕ∞) ≤ f.order := by
  refine nat_le_order fun d hd ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
  · exact coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le hn)
  · simpa [coeff_homogeneousComponent, hd] using congrArg (coeff d) h

/-- The lowest possible homogeneous component of a power is the corresponding power of the
lowest possible homogeneous component. -/
theorem homogeneousComponent_pow_of_le_order {p : ℕ} (hf : p ≤ f.order) (n : ℕ) :
    homogeneousComponent (n * p) (f ^ n) = (homogeneousComponent p f) ^ n := by
  classical
  induction n with
  | zero =>
    ext d
    by_cases hd : d = 0 <;>
      simp [coeff_homogeneousComponent, coeff_one, Finsupp.degree_eq_zero_iff, hd]
  | succ n ih =>
    have hn : (n * p : ℕ) ≤ (f ^ n).order := by
      simpa only [nsmul_eq_mul, Nat.cast_mul] using
        (nsmul_le_nsmul_right hf n).trans (le_order_pow n)
    rw [pow_succ, Nat.succ_mul, homogeneousComponent_mul_of_le_order hn hf, ih, pow_succ]

/-- For a series without constant coefficient, the degree-`n` component of its `n`-th power is the
`n`-th power of its linear part. -/
theorem homogeneousComponent_pow_of_constantCoeff_eq_zero (hf : constantCoeff f = 0) (n : ℕ) :
    homogeneousComponent n (f ^ n) = homogeneousComponent 1 f ^ n := by
  simpa using homogeneousComponent_pow_of_le_order (p := 1)
    (by simpa using one_le_order_iff_constCoeff_eq_zero.mpr hf) n

end Powers

section WeightedOrder

variable {σ τ R : Type*}

open scoped Classical in
/-- A nonzero power series has weighted order `0` with respect to the zero weight. -/
theorem weightedOrder_zero_weight [Semiring R] (f : MvPowerSeries σ R) :
    f.weightedOrder 0 = if f = 0 then (⊤ : ℕ∞) else 0 := by
  by_cases hf : f = 0; · subst hf; simp
  obtain ⟨d, hd, _⟩ :=
    exists_coeff_ne_zero_and_weightedOrder 0 ((ne_zero_iff_weightedOrder_finite 0).mp hf)
  rw [ite_eq_right hf]
  exact le_antisymm ((weightedOrder_le 0 hd).trans_eq (by simp [Finsupp.weight_apply])) bot_le

/-- Scaling a weight vector by `m ≠ 0` multiplies `weightedOrder` by `m`. -/
theorem weightedOrder_smul_weight [Semiring R] (f : MvPowerSeries σ R) {m : ℕ} (hm : m ≠ 0)
    (w : σ → ℕ) : f.weightedOrder (m • w) = m • f.weightedOrder w := by
  by_cases hf : f = 0; · subst hf; simp [hm]
  have hf_fin := (ne_zero_iff_weightedOrder_finite w).mp hf
  obtain ⟨d, hfd, hd⟩ := exists_coeff_ne_zero_and_weightedOrder w hf_fin
  have hwt (e : σ →₀ ℕ) : Finsupp.weight (m • w) e = m * Finsupp.weight w e :=
    (Finsupp.weight_smul_left m w e).trans (nsmul_eq_mul _ _)
  refine le_antisymm ((weightedOrder_le (m • w) hfd).trans_eq (by
      rw [hwt, Nat.cast_mul, ← nsmul_eq_mul, hd]))
    (le_weightedOrder (m • w) fun e he ↦ coeff_eq_zero_of_lt_weightedOrder w ?_)
  rw [← hf_fin] at he ⊢
  rw [hwt, nsmul_eq_mul] at he
  have hlt : m * Finsupp.weight w e < m * (f.weightedOrder w).toNat := by exact_mod_cast he
  exact_mod_cast Nat.lt_of_mul_lt_mul_left hlt

private theorem weightedOrder_rename_le [CommSemiring R] (e : σ ≃ τ) (w : τ → ℕ)
    (f : MvPowerSeries σ R) : f.weightedOrder (w ∘ e) ≤ (renameEquiv R e f).weightedOrder w := by
  refine le_weightedOrder w fun d hd ↦ ?_
  let x := d.equivMapDomain e.symm
  have hx : x.equivMapDomain e = d := by
    simp [x, ← Finsupp.equivMapDomain_trans]
  have hcoeff : coeff d (renameEquiv R e f) = coeff x f := by
    simpa [hx, renameEquiv_apply] using coeff_equivMapDomain_rename e f x
  rw [hcoeff]
  apply coeff_eq_zero_of_lt_weightedOrder (w ∘ e)
  rwa [← hx, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.weight_mapDomain] at hd

/-- Variable renaming pulls back `weightedOrder` along precomposition of weights. -/
@[simp↓] -- Apply before simp unfolds the action of `renameEquiv` to `rename`.
theorem weightedOrder_renameEquiv [CommSemiring R] (e : σ ≃ τ) (w : τ → ℕ)
    (f : MvPowerSeries σ R) : (renameEquiv R e f).weightedOrder w = f.weightedOrder (w ∘ e) :=
  le_antisymm (by simpa [Function.comp_assoc] using
    weightedOrder_rename_le (R := R) e.symm (w ∘ e) (renameEquiv R e f))
    (weightedOrder_rename_le e w f)

/-- Variables with weight zero are absorbed into the coefficient ring via `sumAlgEquiv`. -/
theorem weightedOrder_sumAlgEquiv [Semiring R] {w : σ ⊕ τ → ℕ} (hw : ∀ j, w (.inr j) = 0)
    (f : MvPowerSeries (σ ⊕ τ) R) :
    (sumAlgEquiv ℕ R σ τ f).weightedOrder (w ∘ .inl) = f.weightedOrder w := by
  have hwt (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
      Finsupp.weight w (a.sumElim b) = Finsupp.weight (w ∘ .inl) a := by
    simp only [Finsupp.weight_apply, Finsupp.sum_sumElim, smul_eq_mul]
    dsimp only [Function.comp_def]; simp [hw]
  refine le_antisymm (le_weightedOrder w fun d hd ↦ ?_) (le_weightedOrder (w ∘ .inl) fun a ha ↦ ?_)
  · rw [← Finsupp.comapDomain_sumElim_comapDomain d]
    have hd' : (Finsupp.weight (w ∘ .inl) (d.comapDomain Sum.inl Sum.inl_injective.injOn) : ℕ∞) <
        (sumAlgEquiv ℕ R σ τ f).weightedOrder (w ∘ .inl) := by
      rwa [← hwt (d.comapDomain Sum.inl Sum.inl_injective.injOn)
        (d.comapDomain Sum.inr Sum.inr_injective.injOn), Finsupp.comapDomain_sumElim_comapDomain]
    rw [← coeff_coeff_sumAlgEquiv (R := ℕ), coeff_eq_zero_of_lt_weightedOrder (w ∘ .inl) hd',
      coeff_zero]
  · ext b; rw [coeff_coeff_sumAlgEquiv, coeff_zero]
    exact coeff_eq_zero_of_lt_weightedOrder w (by simpa [hwt] using ha)

end WeightedOrder

section Components

variable {σ R : Type*} [Semiring R]

/-- The degree-zero homogeneous component of a power series is its constant term. -/
@[simp]
theorem homogeneousComponent_zero (f : MvPowerSeries σ R) :
    homogeneousComponent 0 f = C (constantCoeff f) := by
  classical
  ext d
  simp only [coeff_homogeneousComponent, coeff_C, Finsupp.degree_eq_zero_iff]
  split_ifs with h
  · rw [h, coeff_zero_eq_constantCoeff_apply]
  · rfl

/-- A constant series has no homogeneous component in positive degree. -/
@[simp]
theorem homogeneousComponent_C_of_ne_zero {p : ℕ} (hp : p ≠ 0) (r : R) :
    homogeneousComponent p (C r : MvPowerSeries σ R) = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_C, map_zero]
  split_ifs with hd h0 <;> simp_all

/-- **The weighted homogeneous components of a product** are the convolutions of those of the
factors. -/
theorem weightedHomogeneousComponent_mul (w : σ → ℕ) (n : ℕ) (f g : MvPowerSeries σ R) :
    weightedHomogeneousComponent w n (f * g) =
      ∑ p ∈ Finset.antidiagonal n,
        weightedHomogeneousComponent w p.1 f * weightedHomogeneousComponent w p.2 g := by
  classical
  ext d
  simp only [coeff_weightedHomogeneousComponent, map_sum, coeff_mul]
  rw [Finset.sum_comm, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun q hq => ?_
  -- The decomposition `d = q.1 + q.2` contributes to the single index `(weight q.1, weight q.2)`.
  have hpair (p : ℕ × ℕ) : (Finsupp.weight w q.1 = p.1 ∧ Finsupp.weight w q.2 = p.2) ↔
      (Finsupp.weight w q.1, Finsupp.weight w q.2) = p := by rw [Prod.ext_iff]
  simp only [ite_zero_mul_ite_zero, hpair, Finset.sum_ite_eq, Finset.mem_antidiagonal,
    ← Finset.mem_antidiagonal.mp hq, map_add]

/-- **The homogeneous components of a product** are the convolutions of those of the factors. -/
theorem homogeneousComponent_mul (n : ℕ) (f g : MvPowerSeries σ R) :
    homogeneousComponent n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, homogeneousComponent p.1 f * homogeneousComponent p.2 g :=
  weightedHomogeneousComponent_mul 1 n f g

end Components

section Products

variable {σ R : Type*} [CommSemiring R]

/-- The lowest possible homogeneous component of a finite product is the product of the lowest
possible homogeneous components of the factors. -/
theorem homogeneousComponent_prod_of_le_order {ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries σ R} {p : ι → ℕ} (hf : ∀ i ∈ s, p i ≤ (f i).order) :
    homogeneousComponent (∑ i ∈ s, p i) (∏ i ∈ s, f i) =
      ∏ i ∈ s, homogeneousComponent (p i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ((∑ i ∈ s, p i : ℕ) : ℕ∞) ≤ (∏ i ∈ s, f i).order := by
      push_cast
      exact (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).trans
        (le_order_prod f s)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      homogeneousComponent_mul_of_le_order (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The monomial `aᵈ = ∏ᵢ (a i) ^ (d i)` in series without constant coefficient has order at least
the degree of `d`. -/
theorem degree_le_order_prod_pow {ι : Type*} {a : ι → MvPowerSeries σ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (d : ι →₀ ℕ) :
    (d.degree : ℕ∞) ≤ (d.prod fun i k ↦ a i ^ k).order := by
  rw [Finsupp.prod, Finsupp.degree_apply]
  push_cast
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_order_prod _ _)
  simpa using le_order_pow_of_constantCoeff_eq_zero (d i) (ha₀ i)

/-- The degree-`|d|` component of the monomial `aᵈ = ∏ᵢ (a i) ^ (d i)` in series without constant
coefficient is the same monomial in their linear parts. -/
theorem homogeneousComponent_degree_prod_pow {ι : Type*} {a : ι → MvPowerSeries σ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (d : ι →₀ ℕ) :
    homogeneousComponent d.degree (d.prod fun i k ↦ a i ^ k) =
      d.prod fun i k ↦ homogeneousComponent 1 (a i) ^ k := by
  rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_apply,
    homogeneousComponent_prod_of_le_order _ fun i _ ↦ ?_]
  · exact Finset.prod_congr rfl fun i _ ↦
      homogeneousComponent_pow_of_constantCoeff_eq_zero (ha₀ i) _
  · simpa using le_order_pow_of_constantCoeff_eq_zero (d i) (ha₀ i)

/-- Let the series `G j` have zero constant coefficient, and suppose their linear parts span
`s x • X x` over `A` for each variable `x` occurring in `d`. Then some polynomial `P` over `A`,
evaluated at the `G j`, makes `F * P(G)` have coefficient `constantCoeff F * ∏ x, s x ^ d x` at
the multidegree `d`. -/
theorem exists_coeff_mul_aeval_eq_of_mem_span_homogeneousComponent_one {A ι : Type*}
    [CommSemiring A] [Algebra A R] (F : MvPowerSeries σ R) {G : ι → MvPowerSeries σ R}
    (hG : ∀ j, constantCoeff (G j) = 0) (d : σ →₀ ℕ) {s : σ → R}
    (hspan : ∀ x ∈ d.support,
      s x • X x ∈ Submodule.span A (Set.range fun j ↦ homogeneousComponent 1 (G j))) :
    ∃ P : MvPolynomial ι A,
      coeff d (F * MvPolynomial.aeval G P) = constantCoeff F * d.prod fun x k ↦ s x ^ k := by
  classical
  choose a ha using fun x hx ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan x hx)
  -- `L x` is a linear form in the `G j` whose linear part is `s x • X x` when `x ∈ d.support`
  let c (x : σ) : ι →₀ A := if hx : x ∈ d.support then a x hx else 0
  let L (x : σ) : MvPolynomial ι A := (c x).sum fun j b ↦ b • MvPolynomial.X j
  have hL (x : σ) : MvPolynomial.aeval G (L x) = (c x).sum fun j b ↦ b • G j := by
    simp [L, Finsupp.sum]
  have hL₀ (x : σ) : constantCoeff (MvPolynomial.aeval G (L x)) = 0 := by
    simp [hL, Finsupp.sum, algebra_compatible_smul R, hG]
  have hL₁ (x : σ) (hx : x ∈ d.support) :
      homogeneousComponent 1 (MvPolynomial.aeval G (L x)) = s x • X x := by
    rw [hL, show c x = a x hx from dite_eq_left hx]
    simpa [Finsupp.sum, algebra_compatible_smul R] using ha x hx
  refine ⟨d.prod fun x k ↦ L x ^ k, ?_⟩
  have hP : MvPolynomial.aeval G (d.prod fun x k ↦ L x ^ k) =
      d.prod fun x k ↦ MvPolynomial.aeval G (L x) ^ k := by
    simp [Finsupp.prod]
  -- the product has order at least `|d|`, and its degree-`|d|` part is the monomial
  have hcomp : homogeneousComponent d.degree (F * MvPolynomial.aeval G (d.prod fun x k ↦ L x ^ k)) =
      C (constantCoeff F) * monomial d (d.prod fun x k ↦ s x ^ k) := by
    rw [hP, ← Nat.zero_add d.degree,
      homogeneousComponent_mul_of_le_order (by simp) (degree_le_order_prod_pow hL₀ d),
      homogeneousComponent_zero, homogeneousComponent_degree_prod_pow hL₀, monomial_eq d s]
    congr 1
    exact Finsupp.prod_congr fun x hx ↦ by rw [hL₁ x hx]
  simpa [coeff_homogeneousComponent, coeff_C_mul] using congrArg (coeff d) hcomp

end Products

/-- Substitution by a substitutable family of series with zero constant coefficient cannot
decrease order. -/
theorem order_le_order_subst {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Z : σ → MvPowerSeries τ S}
    (ha : HasSubst Z) (hZ : ∀ x, constantCoeff (Z x) = 0) (f : MvPowerSeries σ R) :
    f.order ≤ (f.subst Z).order :=
  (ENat.self_le_mul_left _ (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (le_iInf fun x ↦ one_le_order_iff_constCoeff_eq_zero.2 (hZ x))))).trans
    (le_order_subst ha f)

section Subst

variable {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The linear parts of a substitutable family can be substituted. -/
theorem HasSubst.homogeneousComponent_one {a : σ → MvPowerSeries τ S} (ha : HasSubst a) :
    HasSubst fun i ↦ homogeneousComponent 1 (a i) where
  const_coeff s := by simp
  coeff_zero d := (ha.coeff_zero d).subset fun s hs ↦ by
    simp only [Set.mem_ofPred_eq, coeff_homogeneousComponent] at hs ⊢
    split_ifs at hs
    exacts [hs, (hs rfl).elim]

/-- **The lowest-degree component of a substitution.** If `f` has order at least `p` and the series
`a i` have zero constant coefficient, the degree-`p` component of `f(a)` is the degree-`p` component
of `f` evaluated at the linear parts of the `a i`. -/
theorem homogeneousComponent_subst_of_le_order {f : MvPowerSeries σ R} {p : ℕ}
    (hf : p ≤ f.order) {a : σ → MvPowerSeries τ S} (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) :
    homogeneousComponent p (f.subst a) =
      (homogeneousComponent p f).subst fun i ↦ homogeneousComponent 1 (a i) := by
  ext e
  rw [coeff_homogeneousComponent, coeff_subst ha, coeff_subst ha.homogeneousComponent_one]
  split_ifs with he
  · refine finsum_congr fun d ↦ ?_
    rw [coeff_homogeneousComponent]
    split_ifs with hd
    · rw [← homogeneousComponent_degree_prod_pow ha₀, coeff_homogeneousComponent,
        ite_eq_left (he.trans hd.symm)]
    · rcases lt_or_gt_of_ne hd with hlt | hgt
      · rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hf), zero_smul, zero_smul]
      · rw [coeff_of_lt_order ((Nat.cast_lt.mpr (he.trans_lt hgt)).trans_le
          (degree_le_order_prod_pow ha₀ d)), smul_zero, zero_smul]
  · refine (finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_).symm
    rw [coeff_homogeneousComponent]
    split_ifs with hd
    · rw [← homogeneousComponent_degree_prod_pow ha₀, coeff_homogeneousComponent,
        ite_eq_right (hd ▸ he), smul_zero]
    · rw [zero_smul]

/-- **The linear part of a substitution.** If the series `a i` have zero constant coefficient, the
linear part of `f(a)` is the linear part of `f` evaluated at the linear parts of the `a i`; the
constant term of `f` contributes nothing in degree one. -/
theorem homogeneousComponent_one_subst (f : MvPowerSeries σ R) {a : σ → MvPowerSeries τ S}
    (ha : HasSubst a) (ha₀ : ∀ i, constantCoeff (a i) = 0) :
    homogeneousComponent 1 (f.subst a) =
      (homogeneousComponent 1 f).subst fun i ↦ homogeneousComponent 1 (a i) := by
  have hg : 1 ≤ (f - C (constantCoeff f)).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
  have hC : (C (constantCoeff f) : MvPowerSeries σ R).subst a =
      C (algebraMap R S (constantCoeff f)) := by
    rw [← MvPolynomial.coe_C, subst_coe, MvPolynomial.aeval_C, algebraMap_apply]
  simpa [subst_sub ha, hC] using homogeneousComponent_subst_of_le_order hg ha ha₀

end Subst

/-- Variable renaming along any finite-fiber map commutes with taking a homogeneous component. -/
theorem rename_homogeneousComponent {σ τ R : Type*} [CommSemiring R] (e : σ → τ)
    [Filter.TendstoCofinite e] (m : ℕ) (f : MvPowerSeries σ R) :
    rename e (homogeneousComponent m f) = homogeneousComponent m (rename e f) := by
  classical
  ext d
  rw [coeff_rename, coeff_homogeneousComponent, coeff_rename]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hmap : Finsupp.mapDomain e u = d := by simpa using hu
    have hdeg : u.degree = m := by rw [← Finsupp.degree_mapDomain e u, hmap, hd]
    rw [coeff_homogeneousComponent, ite_eq_left hdeg]
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hmap : Finsupp.mapDomain e u = d := by simpa using hu
    have hdeg : u.degree ≠ m := fun h ↦ hd (by rw [← hmap, Finsupp.degree_mapDomain, h])
    rw [coeff_homogeneousComponent, ite_eq_right hdeg]

/-- Setting the variables outside the range of an embedding to zero commutes with taking a
homogeneous component. -/
theorem killCompl_homogeneousComponent {σ τ R : Type*} [CommSemiring R] (e : σ ↪ τ) (m : ℕ)
    (f : MvPowerSeries τ R) :
    killCompl e (homogeneousComponent m f) = homogeneousComponent m (killCompl e f) := by
  ext d
  simp only [coeff_killCompl, coeff_homogeneousComponent, Finsupp.embDomain_eq_mapDomain,
    Finsupp.degree_mapDomain]

section Polynomial

variable {σ τ R : Type*} [Finite σ]

/-- The degree-`n` homogeneous component of a power series in finitely many variables, as a
polynomial. -/
noncomputable def homogeneousComponentPolynomial [CommSemiring R] (n : ℕ)
    (f : MvPowerSeries σ R) :
    MvPolynomial σ R :=
  MvPolynomial.homogeneousComponent n (truncTotal (n + 1) f)

@[simp]
theorem coe_homogeneousComponentPolynomial [CommSemiring R] (n : ℕ) (f : MvPowerSeries σ R) :
    (homogeneousComponentPolynomial n f : MvPowerSeries σ R) = homogeneousComponent n f := by
  ext d
  rw [MvPolynomial.coeff_coe, homogeneousComponentPolynomial,
    MvPolynomial.coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hd
  · exact coeff_truncTotal _ (by omega)
  · rfl

/-- The degree-`n` homogeneous polynomial retains exactly the coefficients of total degree `n`. -/
theorem coeff_homogeneousComponentPolynomial [CommSemiring R] (n : ℕ) (d : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    (homogeneousComponentPolynomial n f).coeff d = if d.degree = n then coeff d f else 0 := by
  rw [← MvPolynomial.coeff_coe, coe_homogeneousComponentPolynomial, coeff_homogeneousComponent]

theorem isHomogeneous_homogeneousComponentPolynomial [CommSemiring R] (n : ℕ)
    (f : MvPowerSeries σ R) :
    (homogeneousComponentPolynomial n f).IsHomogeneous n :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

/-- The total-degree truncation `truncTotal N f` decomposes as the sum of the polynomial
homogeneous components of `f` of degree `< N`. -/
theorem truncTotal_eq_sum_homogeneousComponentPolynomial [CommSemiring R] (N : ℕ)
    (f : MvPowerSeries σ R) :
    truncTotal N f = ∑ m ∈ Finset.range N, homogeneousComponentPolynomial m f := by
  apply MvPolynomial.coe_inj.mp
  rw [truncTotal_eq_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, coe_homogeneousComponentPolynomial]

/-- Truncating an `n`-truncation at total degree `m ≤ n` recovers the `m`-truncation. -/
theorem truncTotal_truncTotal_coe [CommSemiring R] {m n : ℕ} (h : m ≤ n)
    (f : MvPowerSeries σ R) :
    truncTotal m (truncTotal n f : MvPowerSeries σ R) = truncTotal m f := by
  ext d
  by_cases hd : d.degree < m
  · rw [coeff_truncTotal _ hd, coeff_truncTotal _ hd, MvPolynomial.coeff_coe,
      coeff_truncTotal _ (hd.trans_le h)]
  · rw [coeff_truncTotal_eq_zero _ (not_lt.mp hd), coeff_truncTotal_eq_zero _ (not_lt.mp hd)]

/-- Variable renaming commutes with `homogeneousComponentPolynomial`. -/
theorem rename_homogeneousComponentPolynomial [Finite τ] [CommSemiring R] (e : σ → τ) (m : ℕ)
    (f : MvPowerSeries σ R) :
    MvPolynomial.rename e (homogeneousComponentPolynomial m f) =
      homogeneousComponentPolynomial m (rename e f) := by
  apply MvPolynomial.coe_inj.mp
  rw [← rename_coe, coe_homogeneousComponentPolynomial, coe_homogeneousComponentPolynomial,
    rename_homogeneousComponent]

/-- Variable renaming commutes with `truncTotal`. -/
theorem rename_truncTotal [Finite τ] [CommSemiring R] (e : σ → τ) (N : ℕ)
    (f : MvPowerSeries σ R) :
    MvPolynomial.rename e (truncTotal N f) = truncTotal N (rename e f) := by
  apply MvPolynomial.coe_inj.mp
  rw [← rename_coe, truncTotal_eq_sum, truncTotal_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ rename_homogeneousComponent e m f

/-- If `f` vanishes below degree `n` and the series `a i` have no constant term, the degree-`n`
part of `f(a)` is the polynomial degree-`n` part of `f` evaluated at polynomials `l i` equal to the
linear parts of the `a i`. -/
theorem homogeneousComponent_subst_eq_coe_aeval {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} {f : MvPowerSeries σ R} (hn : n ≤ f.order)
    {a : σ → MvPowerSeries τ S} (ha₀ : ∀ i, constantCoeff (a i) = 0)
    {l : σ → MvPolynomial τ S} (hl : ∀ i, homogeneousComponent 1 (a i) = l i) :
    homogeneousComponent n (f.subst a) =
      (MvPolynomial.aeval l (homogeneousComponentPolynomial n f) : MvPowerSeries τ S) := by
  rw [homogeneousComponent_subst_of_le_order hn (hasSubst_of_constantCoeff_zero ha₀) ha₀,
    ← coe_homogeneousComponentPolynomial, subst_coe]
  simp_rw [hl]
  simpa using (MvPolynomial.comp_aeval_apply
    ((MvPolynomial.coeToMvPowerSeries.algHom S).restrictScalars R)
    (homogeneousComponentPolynomial n f) (f := l)).symm

end Polynomial

section Differences

variable {σ τ R : Type*} {n : ℕ}

section Ring

variable [Ring R]

/-- The order of `x y - x' y'` is at least the smaller of the orders of `(x - x') y` and
`x' (y - y')`. -/
theorem le_order_mul_sub_mul {x x' y y' : MvPowerSeries τ R} {m : ℕ∞}
    (h₁ : m ≤ (x - x').order + y.order) (h₂ : m ≤ x'.order + (y - y').order) :
    m ≤ (x * y - x' * y').order := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact le_order_add (h₁.trans le_order_mul) (h₂.trans le_order_mul)

/-- If `x - y` has order at least `n` and `x`, `y` have zero constant coefficient, then
`xᵏ - yᵏ` has order at least `n + k - 1`. -/
theorem le_order_pow_sub_pow {x y : MvPowerSeries τ R} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (hxy : (n : ℕ∞) ≤ (x - y).order) {k : ℕ} :
    ((n + k - 1 : ℕ) : ℕ∞) ≤ (x ^ k - y ^ k).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine le_order_mul_sub_mul ((add_le_add ih (one_le_order_iff_constCoeff_eq_zero.mpr
      hx)).trans' ?_) ((add_le_add (le_order_pow_of_constantCoeff_eq_zero k hy) hxy).trans' ?_)
    · exact_mod_cast (by omega : n + (k + 1) - 1 ≤ n + k - 1 + 1)
    · exact_mod_cast (by omega : n + (k + 1) - 1 ≤ k + n)

/-- If `f` and `g` have zero constant coefficient and `2 ≤ k`, then the order of `f ^ k - g ^ k`
is at least one more than that of `f - g`. It is strictly larger unless `f = g`, when both
differences are `0` and have order `⊤`. -/
theorem order_sub_add_one_le_order_pow_sub_pow {f g : MvPowerSeries σ R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) {k : ℕ} (hk : 2 ≤ k) :
    (f - g).order + 1 ≤ (f ^ k - g ^ k).order := by
  cases h : (f - g).order using ENat.recTopCoe with
  | top =>
    rw [order_eq_top_iff, sub_eq_zero] at h
    simp [h]
  | coe m =>
    exact (le_order_pow_sub_pow hf hg h.ge).trans'
      (by exact_mod_cast (by omega : m + 1 ≤ m + k - 1))

end Ring

variable [CommRing R]

/-- **Monomials in close arguments are closer.** If the series `a i` and `b i` have zero constant
coefficient and `a i - b i` has order at least `n` for every `i`, then the monomials
`aᵈ` and `bᵈ` differ by a series of order at least `n + |d| - 1`. -/
theorem le_order_prod_pow_sub_prod_pow {ι : Type*} {a b : ι → MvPowerSeries τ R}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) (d : ι →₀ ℕ) :
    ((n + d.degree - 1 : ℕ) : ℕ∞) ≤
      ((d.prod fun i k ↦ a i ^ k) - d.prod fun i k ↦ b i ^ k).order := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i k f _ _ ih =>
    have hprod (c : ι → MvPowerSeries τ R) : ((Finsupp.single i k + f).prod fun i k ↦ c i ^ k) =
        c i ^ k * f.prod fun i k ↦ c i ^ k := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i k ↦ c i ^ k) (pow_zero _)]
    rw [hprod, hprod, map_add, Finsupp.degree_single]
    refine le_order_mul_sub_mul ((add_le_add (le_order_pow_sub_pow (ha₀ i) (hb₀ i) (hab i))
      (degree_le_order_prod_pow ha₀ f)).trans' ?_)
      ((add_le_add (le_order_pow_of_constantCoeff_eq_zero k (hb₀ i)) ih).trans' ?_)
    · exact_mod_cast (by omega : n + (k + f.degree) - 1 ≤ n + k - 1 + f.degree)
    · exact_mod_cast (by omega : n + (k + f.degree) - 1 ≤ k + (n + f.degree - 1))

/-- **Substitution is Lipschitz for the order.** Let `H` have order at least `k`, and let the
series `a i` and `b i` have zero constant coefficient, with `a i - b i` of order at least `n`.
Then `H(a) - H(b)` has order at least `n + k - 1`. -/
theorem le_order_subst_sub_subst {S : Type*} [CommRing S] [Algebra R S]
    {H : MvPowerSeries σ R} {k : ℕ} (hH : (k : ℕ∞) ≤ H.order) {a b : σ → MvPowerSeries τ S}
    (ha : HasSubst a) (hb : HasSubst b)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) :
    ((n + k - 1 : ℕ) : ℕ∞) ≤ (H.subst a - H.subst b).order := by
  refine nat_le_order fun e he ↦ ?_
  rw [coeff_subst_sub_subst ha hb]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | _
  · simp
  by_cases hdk : d.degree < k
  · rw [coeff_of_lt_order (hH.trans_lt' (by exact_mod_cast hdk)), zero_smul]
  · rw [coeff_of_lt_order ((le_order_prod_pow_sub_prod_pow ha₀ hb₀ hab d).trans_lt'
      (by exact_mod_cast (by omega : e.degree < n + d.degree - 1))), smul_zero]

/-- **Multiplying a substitution by a series without constant term gains one order.** If the series
`s`, `a i` and `b i` have zero constant coefficient and `a i - b i` has order at least `n` for every
`i`, then `s H(a) - s H(b)` has order at least `n + 1`. No condition on `H` is needed. -/
theorem le_order_mul_subst_sub_mul_subst {S : Type*} [CommRing S] [Algebra R S]
    (H : MvPowerSeries σ R) {s : MvPowerSeries τ S} (hs : constantCoeff s = 0)
    {a b : σ → MvPowerSeries τ S} (ha : HasSubst a) (hb : HasSubst b)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (s * H.subst a - s * H.subst b).order := by
  -- removing the constant term of `H` does not change the difference
  have h := le_order_subst_sub_subst (H := H - C (constantCoeff H)) (k := 1)
    (by simp [one_le_order_iff_constCoeff_eq_zero]) ha hb ha₀ hb₀ hab
  have hC {c : σ → MvPowerSeries τ S} (hc : HasSubst c) :
      (C (constantCoeff H) : MvPowerSeries σ R).subst c = C (algebraMap R S (constantCoeff H)) := by
    simpa [algebraMap_apply] using (substAlgHom hc).commutes (constantCoeff H)
  rw [subst_sub ha, subst_sub hb, hC ha, hC hb, sub_sub_sub_cancel_right, Nat.add_sub_cancel] at h
  rw [← mul_sub, add_comm, Nat.cast_add, Nat.cast_one]
  exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr hs) h).trans le_order_mul

/-- **The linear part of a difference of substitutions.** If the series `a i` and `b i` have zero
constant coefficient and `a i - b i` has order at least `n`, then in degrees at most `n` the
coefficients of `H(a) - H(b)` are those of `∑ᵢ hᵢ • (a i - b i)`, where `hᵢ` is the coefficient
of `Xᵢ` in `H`. -/
theorem coeff_subst_sub_subst_of_degree_le {S : Type*} [CommRing S] [Algebra R S] [Fintype σ]
    (H : MvPowerSeries σ R) {a b : σ → MvPowerSeries τ S}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) {e : τ →₀ ℕ} (he : e.degree ≤ n) :
    coeff e (H.subst a - H.subst b) =
      ∑ i, coeff (Finsupp.single i 1) H • coeff e (a i - b i) := by
  classical
  rw [coeff_subst_sub_subst (hasSubst_of_constantCoeff_zero ha₀)
    (hasSubst_of_constantCoeff_zero hb₀), finsum_eq_sum_of_support_subset (s := Finset.univ.image
    fun i ↦ Finsupp.single i 1), Finset.sum_image fun i _ j _ h ↦ by
      simpa using Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.prod_single_index (h := fun i k ↦ a i ^ k) (pow_zero _),
      Finsupp.prod_single_index (h := fun i k ↦ b i ^ k) (pow_zero _), pow_one, pow_one]
  · intro d hd
    rw [Function.mem_support] at hd
    rcases eq_or_ne d 0 with rfl | hd₀
    · simp at hd
    by_cases hd₁ : d.degree = 1
    · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd₁
      simp
    · refine absurd ?_ hd
      rw [coeff_of_lt_order ((le_order_prod_pow_sub_prod_pow ha₀ hb₀ hab d).trans_lt'
        (by exact_mod_cast (by have := (Finsupp.degree_eq_zero_iff d).not.mpr hd₀; omega :
          e.degree < n + d.degree - 1))), smul_zero]

end Differences

/-- Below degree `n + 1`, multiplying a series `e` of order at least `n` by `q` scales it by the
constant coefficient of `q`. -/
theorem coeff_mul_eq_coeff_mul_constantCoeff_of_le_order {σ R : Type*} [Semiring R]
    {e : MvPowerSeries σ R} {n : ℕ} (he : n ≤ e.order) (q : MvPowerSeries σ R) {m : σ →₀ ℕ}
    (hm : m.degree ≤ n) :
    coeff m (e * q) = coeff m e * constantCoeff q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (m, 0) ?_ (by simp), coeff_zero_eq_constantCoeff_apply]
  -- every other term has a factor `coeff i e` with `|i| < |m| ≤ n`
  rintro ⟨i, j⟩ hij hne
  rw [Finset.mem_antidiagonal] at hij
  have hj : j.degree ≠ 0 := (Finsupp.degree_eq_zero_iff j).not.mpr fun hj ↦ hne (by simp_all)
  have hdeg : i.degree + j.degree = m.degree := by rw [← map_add, hij]
  rw [coeff_of_lt_order (he.trans_lt' (by exact_mod_cast (by omega : i.degree < n))), zero_mul]

section Perturbation

variable {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Monomials of a perturbed substitution.** If `b` agrees with `a` except that
`b s = a s + e`, and all the series `a t` and `b t` have zero constant coefficient, then each
monomial in `b` differs from the same monomial in `a` by `e * Q d`, where the constant coefficient
of `Q d` is `1` for the monomial `Xₛ` and `0` otherwise. -/
private theorem exists_prod_pow_eq_add_mul_constantCoeff [DecidableEq σ]
    {a b : σ → MvPowerSeries τ S} (ha₀ : ∀ t, constantCoeff (a t) = 0) {s : σ}
    {e : MvPowerSeries τ S} (hbs : b s = a s + e) (hb : ∀ t ≠ s, b t = a t)
    (hb₀ : ∀ t, constantCoeff (b t) = 0) :
    ∃ Q : (σ →₀ ℕ) → MvPowerSeries τ S,
      (∀ d : σ →₀ ℕ, (d.prod fun t k ↦ b t ^ k) = (d.prod fun t k ↦ a t ^ k) + e * Q d) ∧
      ∀ d : σ →₀ ℕ, constantCoeff (Q d) = if d = Finsupp.single s 1 then 1 else 0 := by
  -- each monomial splits as a power of the perturbed entry times a factor `c d` not involving it
  set c : (σ →₀ ℕ) → MvPowerSeries τ S := fun d ↦ (d.erase s).prod fun t k ↦ a t ^ k
  have hprod (x : σ → MvPowerSeries τ S) (hx : ∀ t ≠ s, x t = a t) (d : σ →₀ ℕ) :
      (d.prod fun t k ↦ x t ^ k) = x s ^ d s * c d := by
    rw [← Finsupp.mul_prod_erase' d s _ fun _ ↦ pow_zero _]
    congr 1
    exact Finsupp.prod_congr fun t ht ↦ by rw [hx t (by rintro rfl; simp at ht)]
  -- so the monomials in `b` and in `a` differ by `e` times `Q d`
  set Q : (σ →₀ ℕ) → MvPowerSeries τ S := fun d ↦
    (∑ i ∈ Finset.range (d s), b s ^ i * a s ^ (d s - 1 - i)) * c d
  have hQ (d : σ →₀ ℕ) : (d.prod fun t k ↦ b t ^ k) = (d.prod fun t k ↦ a t ^ k) + e * Q d := by
    rw [hprod b hb d, hprod a (fun _ _ ↦ rfl) d]
    have hsub : b s - a s = e := by rw [hbs, add_sub_cancel_left]
    have hpow := geom_sum₂_mul (b s) (a s) (d s)
    rw [hsub] at hpow
    linear_combination -(c d) * hpow
  -- only the monomial `Xₛ` contributes a constant coefficient to `Q`
  have hQ₀ (d : σ →₀ ℕ) : constantCoeff (Q d) = if d = Finsupp.single s 1 then 1 else 0 := by
    have hgeom : constantCoeff (∑ i ∈ Finset.range (d s), b s ^ i * a s ^ (d s - 1 - i)) =
        (d s : S) * 0 ^ (d s - 1) := by
      simp [map_sum, hb₀, ha₀, geom_sum₂_self]
    simp only [Q, map_mul, hgeom]
    split_ifs with hd
    · subst hd
      simp [c]
    · by_cases h₁ : d.erase s = 0
      · have h₀ : d s ≠ 1 := fun h₀ ↦ hd <| by
          rw [← Finsupp.single_add_erase s d, h₁, h₀, add_zero]
        rcases Nat.lt_or_gt_of_ne h₀ with h₀ | h₀
        · simp [show d s = 0 by omega]
        · simp [zero_pow (show d s - 1 ≠ 0 by omega)]
      · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr h₁
        have hc : constantCoeff (c d) = 0 := by
          simp only [c, Finsupp.prod, map_prod, map_pow, ha₀]
          exact Finset.prod_eq_zero ht (zero_pow (Finsupp.mem_support_iff.mp ht))
        simp [hc]
  exact ⟨Q, hQ, hQ₀⟩

/-- **The lowest-order effect of perturbing a substitution.** Let the series `a t` have zero
constant coefficient, and perturb the entry `a s` by a series `e` of order at least `n ≥ 1`. Then
`f(a)` changes by `c e`, where `c` is the coefficient of `Xₛ` in `f`, up to terms of degree greater
than `n`. -/
theorem le_order_subst_update_add_sub [DecidableEq σ] (f : MvPowerSeries σ R)
    {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (ha₀ : ∀ t, constantCoeff (a t) = 0) (s : σ)
    {e : MvPowerSeries τ S} {n : ℕ} (hn : n ≠ 0) (he : n ≤ e.order) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (f.subst (Function.update a s (a s + e)) - f.subst a -
      algebraMap R S (coeff (Finsupp.single s 1) f) • e).order := by
  set b := Function.update a s (a s + e)
  have he₀ : constantCoeff e = 0 := one_le_order_iff_constCoeff_eq_zero.mp <|
    (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)).trans he
  have hb₀ (t : σ) : constantCoeff (b t) = 0 := by
    rcases eq_or_ne t s with rfl | ht
    · simp [b, ha₀, he₀]
    · simp [b, ht, ha₀]
  have hb : HasSubst b := by
    refine ⟨fun t ↦ by simp [hb₀ t], fun d ↦ ((ha.coeff_zero d).union
      (Set.finite_singleton s)).subset fun t ht ↦ ?_⟩
    rcases eq_or_ne t s with rfl | hts
    · exact Or.inr rfl
    · exact Or.inl (by simpa [b, hts] using ht)
  obtain ⟨Q, hQ, hQ₀⟩ := exists_prod_pow_eq_add_mul_constantCoeff (s := s) (e := e) ha₀
    (by simp [b]) (fun t ht ↦ by simp [b, ht]) hb₀
  refine nat_le_order fun m hm ↦ ?_
  have hfin := coeff_subst_finite ha f m
  rw [map_sub, map_sub, coeff_subst hb, coeff_subst ha, coeff_smul, sub_eq_zero, sub_eq_iff_eq_add']
  -- below degree `n + 1`, multiplying `e` by `Q d` scales it by the constant coefficient of `Q d`
  simp_rw [hQ, map_add,
    coeff_mul_eq_coeff_mul_constantCoeff_of_le_order he _ (Nat.lt_succ_iff.mp hm), hQ₀, smul_add]
  rw [finsum_add_distrib hfin, add_right_inj, finsum_eq_single _ (Finsupp.single s 1)]
  · simp [Algebra.smul_def]
  · intro d hd
    simp [hd]
  · refine (Set.finite_singleton (Finsupp.single s 1)).subset fun d hd ↦ ?_
    by_contra h
    exact hd (by simp [show d ≠ Finsupp.single s 1 from h])

end Perturbation

open Finsupp

variable {R : Type*} {f : MvPowerSeries (Fin 2) R}

/-- A series whose two linear coefficients are one has degree-one homogeneous component
`X + Y`, independently of its constant coefficient. -/
theorem homogeneousComponent_one_eq_X_add_X [Semiring R]
    (hX : coeff (single 0 1) f = 1) (hY : coeff (single 1 1) f = 1) :
    homogeneousComponent 1 f = X 0 + X 1 := by
  simpa [Fin.sum_univ_two, hX, hY] using homogeneousComponent_one_eq_sum f

section Ring

variable [Ring R]

/-- A power series in two variables with zero constant coefficient and linear part `X + Y` differs
from `X + Y` by a series of order at least two. -/
theorem two_le_order_sub_X_add_X (h₀ : f.constantCoeff = 0)
    (hX : coeff (single 0 1) f = 1) (hY : coeff (single 1 1) f = 1) :
    2 ≤ (f - (X 0 + X 1)).order := by
  refine nat_le_order (n := 2) fun d hd => ?_
  have hdeg : d.degree = 0 ∨ d.degree = 1 := by omega
  rcases hdeg with hdeg | hdeg
  · simp [(degree_eq_zero_iff d).mp hdeg, h₀]
  · have hc := congrArg (coeff d) (homogeneousComponent_one_eq_X_add_X hX hY)
    simp only [coeff_homogeneousComponent, ite_eq_left hdeg] at hc
    simp [hc]

end Ring

/-- A series that vanishes on both coordinate blocks has total order at least two. -/
theorem two_le_order_of_killCompl_sum_eq_zero {σ τ : Type*} [CommSemiring R]
    (f : MvPowerSeries (σ ⊕ τ) R)
    (hl : killCompl Function.Embedding.inl f = 0)
    (hr : killCompl Function.Embedding.inr f = 0) : 2 ≤ f.order := by
  refine nat_le_order (n := 2) fun d hd ↦ ?_
  have hdeg : d.degree = 0 ∨ d.degree = 1 := by lia
  rcases hdeg with hdeg | hdeg
  · rw [(Finsupp.degree_eq_zero_iff d).mp hdeg]
    have h := congrArg (coeff 0) hl
    simpa only [coeff_killCompl, Finsupp.embDomain_zero, map_zero] using h
  · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hdeg
    cases i with
    | inl i =>
      have h := congrArg (coeff (Finsupp.single i 1)) hl
      simpa only [coeff_killCompl, Finsupp.embDomain_single, Function.Embedding.inl_apply,
        map_zero] using h
    | inr i =>
      have h := congrArg (coeff (Finsupp.single i 1)) hr
      simpa only [coeff_killCompl, Finsupp.embDomain_single, Function.Embedding.inr_apply,
        map_zero] using h

section CommRing

variable {τ S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `f` has linear part `X + Y`, the linear part of `f(x, y)` is the sum of the linear parts
of `x` and `y`, for `x` and `y` without constant coefficient. -/
theorem homogeneousComponent_one_subst_pair
    (hX : coeff (single 0 1) f = 1) (hY : coeff (single 1 1) f = 1) {x y : MvPowerSeries τ S}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    homogeneousComponent 1 (f.subst ![x, y]) =
      homogeneousComponent 1 x + homogeneousComponent 1 y := by
  have hxy : HasSubst ![x, y] := hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [hx, hy]
  have hl := hxy.homogeneousComponent_one
  rw [homogeneousComponent_one_subst f hxy (fun i ↦ by fin_cases i <;> simp [hx, hy]),
    homogeneousComponent_one_eq_X_add_X hX hY, subst_add hl, subst_X hl, subst_X hl]
  simp

end CommRing

end MvPowerSeries

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R]

/-- The linear part of a one-variable power series placed in the variable `i` is its linear
coefficient times `X i`. -/
theorem homogeneousComponent_one_toMvPowerSeries (φ : R⟦X⟧) (i : σ) :
    MvPowerSeries.homogeneousComponent 1 (φ.toMvPowerSeries i) =
      MvPowerSeries.C (coeff 1 φ) * MvPowerSeries.X i := by
  rw [toMvPowerSeries_apply, ← MvPowerSeries.rename_homogeneousComponent,
    MvPowerSeries.homogeneousComponent_one_eq_C_mul_X, map_mul, MvPowerSeries.rename_C,
    MvPowerSeries.rename_X, coeff_def Finsupp.single_eq_same]

end PowerSeries

namespace MvPowerSeries

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **The lowest jet under a separate-variable substitution.** If `F` has order at least `p` and
`φ` has no constant term, the degree-`p` component of `F(φ(X_1), φ(X_2), …)` is `φ'(0)ᵖ` times the
degree-`p` component of `F`. -/
theorem homogeneousComponent_subst_toMvPowerSeries {F : MvPowerSeries σ R} {p : ℕ}
    (hp : p ≤ F.order) {φ : PowerSeries S} (hφ : PowerSeries.constantCoeff φ = 0) :
    homogeneousComponent p (F.subst fun i ↦ φ.toMvPowerSeries i) =
      PowerSeries.coeff 1 φ ^ p • (homogeneousComponent p F).map (algebraMap R S) := by
  have ha : HasSubst fun i ↦ φ.toMvPowerSeries (σ := σ) i := HasSubst.toMvPowerSeries hφ
  have ha₀ (i : σ) : constantCoeff (φ.toMvPowerSeries i) = 0 := by simpa using hφ
  have hlin : (fun i ↦ homogeneousComponent 1 (φ.toMvPowerSeries (σ := σ) i)) =
      Function.const σ (PowerSeries.coeff 1 φ) • X := by
    ext1 i
    simp only [PowerSeries.homogeneousComponent_one_toMvPowerSeries, Pi.smul_apply',
      Function.const_apply, smul_eq_C_mul]
  rw [homogeneousComponent_subst_of_le_order hp ha ha₀, hlin, ← substAlgHom_apply
    (HasSubst.smul_X _), substAlgHom_apply_eq_subst_map, ← rescale_eq_subst]
  refine rescale_homogeneous_eq_smul fun d hd ↦ ?_
  by_contra hne
  have h0 : coeff d ((homogeneousComponent p F).map (algebraMap R S)) = 0 := by
    rw [coeff_map, coeff_homogeneousComponent, ite_eq_right hne, map_zero]
  exact hd h0

/-- Up to the order of `F`, the coefficients of `F(φ(X_1), φ(X_2), …)` are those of `F`, multiplied
by `φ'(0)` to the power of the total degree. -/
theorem coeff_subst_toMvPowerSeries_of_le_order {F : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hd : (d.degree : ℕ∞) ≤ F.order) {φ : PowerSeries S} (hφ : PowerSeries.constantCoeff φ = 0) :
    coeff d (F.subst fun i ↦ φ.toMvPowerSeries i) =
      PowerSeries.coeff 1 φ ^ d.degree * algebraMap R S (coeff d F) := by
  have h := congrArg (coeff d) (homogeneousComponent_subst_toMvPowerSeries hd hφ)
  rwa [coeff_homogeneousComponent, ite_eq_left rfl, coeff_smul, coeff_map,
    coeff_homogeneousComponent, ite_eq_left rfl] at h

/-- For a tangent coordinate `χ = X + O(X²)`, the components of `F(χ(X_1), χ(X_2), …)` up to the
order of `F` are those of `F`. -/
theorem homogeneousComponent_subst_toMvPowerSeries_of_coeff_one_eq_one
    {F : MvPowerSeries σ R} {p : ℕ} (hp : p ≤ F.order) {χ : PowerSeries R}
    (hχ₀ : PowerSeries.constantCoeff χ = 0) (hχ₁ : PowerSeries.coeff 1 χ = 1) :
    homogeneousComponent p (F.subst fun i ↦ χ.toMvPowerSeries i) = homogeneousComponent p F := by
  rw [homogeneousComponent_subst_toMvPowerSeries hp hχ₀, hχ₁, one_pow, one_smul,
    Algebra.algebraMap_self, map_id, RingHom.id_apply]

/-- If `algebraMap R S` is injective and the linear coefficient of `φ` is not a zero divisor,
substituting `φ(X_i)` for every variable `X_i` preserves the order. -/
theorem order_subst_toMvPowerSeries [FaithfulSMul R S] (F : MvPowerSeries σ R)
    {φ : PowerSeries S} (hφ₀ : PowerSeries.constantCoeff φ = 0)
    (hφ₁ : PowerSeries.coeff 1 φ ∈ nonZeroDivisors S) :
    (F.subst fun i ↦ φ.toMvPowerSeries i).order = F.order := by
  have ha₀ (i : σ) : constantCoeff (φ.toMvPowerSeries i) = 0 := by simpa using hφ₀
  refine le_antisymm ?_ (order_le_order_subst (HasSubst.toMvPowerSeries hφ₀) ha₀ F)
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨d, hd, hdeg⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp hF)
  rw [← hdeg]
  refine order_le fun h ↦ hd ?_
  rwa [coeff_subst_toMvPowerSeries_of_le_order hdeg.le hφ₀,
    mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hφ₁ _),
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)] at h

end MvPowerSeries
