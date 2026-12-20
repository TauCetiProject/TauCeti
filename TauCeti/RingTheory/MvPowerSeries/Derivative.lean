/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Partial derivatives of multivariate power series: order and the chain rule

A partial derivative lowers the order of a multivariate power series by at most one. Over a
commutative semiring without additive torsion the order is in turn detected by the partial
derivatives: `f` has order at least `n + 1`, for `n : ℕ∞`, exactly when its constant coefficient
vanishes and each of its partial derivatives has order at least `n`.

Applied to the Taylor expansion of a polynomial at a point, this is the characterization of the
order of vanishing of the polynomial at the point by its partial derivatives
(`MvPolynomial.le_orderAt_iff_eval_foldl_pderiv`).

Partial derivatives also obey the **chain rule** for substitution: if `a : σ → R⟦τ⟧` is a
family of power series that can be substituted (`MvPowerSeries.HasSubst a`), then
`∂ᵢ (f ∘ a) = ∑ⱼ (∂ⱼ f ∘ a) · ∂ᵢ aⱼ` for every `f : R⟦σ⟧` with finitely many variables. For
polynomials `f` this is the Leibniz rule; it extends to power series because both sides are
continuous in `f` for the coefficientwise topology, in which polynomials are dense. The
one-variable case of Mathlib, `PowerSeries.derivative_subst`, substitutes into a one-variable
series only; here the substituted series may have any number of variables.

## Main results

* `Matrix.pderiv_subst_toMvPolynomial`: for a matrix substitution, the derivative is the sum of
  the substituted derivatives weighted by a column of the matrix, by `MvPowerSeries.pderiv_subst`
  and `Matrix.pderiv_toMvPolynomial`.
* `MvPowerSeries.le_order_pderiv`: if `n + 1 ≤ f.order` then `n ≤ (pderiv i f).order`.
* `MvPowerSeries.pderiv_map`: partial differentiation commutes with a change of coefficients.
* `MvPowerSeries.killCompl_pderiv`: setting the variables outside the range of an embedding `e` to
  zero commutes with the partial derivative in a variable `e i` of that range.
* `MvPowerSeries.coeff_pderiv_mem`: partial derivatives keep the coefficients in an additive
  submonoid, such as a subring.
* `MvPowerSeries.coeff_iterate_pderiv`: the coefficients of `∂ᵢᵏ f` are those of `f` shifted by
  `k` in `X i` and multiplied by a falling factorial.
* `MvPowerSeries.iterate_pderiv_eq_zero_iff`: over a commutative semiring without additive
  torsion, `∂ᵢᵏ f = 0` exactly when `f` has degree less than `k` in `X i`.
* `MvPowerSeries.succ_le_order_iff`: `n + 1 ≤ f.order` if and only if the constant coefficient of
  `f` vanishes and `n ≤ (pderiv i f).order` for every `i`.
* `MvPowerSeries.eq_zero_of_pderiv_eq_zero_of_subst_eq_zero`: over a ring without additive
  torsion, a series vanishes if its partial derivative in `X i` and its value at `X i = 0` do.
* `MvPowerSeries.eq_zero_of_pderiv_eq_pderiv_of_subst_eq_zero`: over a ring without additive
  torsion, a series vanishes if its partial derivatives in `X i` and `X j ≠ X i` agree and its
  value at `X i = 0` vanishes.
* `MvPowerSeries.WithPiTopology.continuous_pderiv`: a partial derivative is continuous for the
  coefficientwise topology.
* `MvPowerSeries.pderiv_subst`: the chain rule for substitution into a multivariate power series.
* `MvPowerSeries.pderiv_substAlgHom`: the chain rule for substitution over a coefficient algebra.
* `PowerSeries.pderiv_subst`: the chain rule for substitution of a multivariate power series into
  a one-variable power series.

## Implementation notes

The uniqueness of solutions of the transport equation,
`MvPowerSeries.eq_zero_of_pderiv_eq_pderiv_of_subst_eq_zero`, follows
`New.CMLattice.eq_of_pderiv_sub_eq_of_rescale_eq` in `grh/src/Lib/CM/Integrality/LogTheta.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*}

/-- A partial derivative lowers the order of a power series by at most one. -/
theorem le_order_pderiv [CommSemiring R] {f : MvPowerSeries σ R} {n : ℕ∞}
    (h : n + 1 ≤ f.order) (i : σ) : n ≤ (pderiv i f).order := by
  refine le_order fun d hd ↦ ?_
  rw [coeff_pderiv, coeff_of_lt_order (lt_of_lt_of_le ?_ h), zero_mul]
  simpa only [map_add, degree_single, Nat.cast_add, Nat.cast_one] using
    (ENat.add_lt_add_iff_right ENat.one_ne_top).mpr hd

/-- Partial differentiation keeps the coefficients in an additive submonoid of the coefficient
ring, such as a subring. -/
theorem coeff_pderiv_mem [CommSemiring R] {S : Type*} [SetLike S R] [AddSubmonoidClass S R]
    {s : S} {f : MvPowerSeries σ R} (hf : ∀ m, coeff m f ∈ s) (i : σ) (m : σ →₀ ℕ) :
    coeff m (pderiv i f) ∈ s := by
  rw [coeff_pderiv, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
  exact nsmul_mem (hf _) _

/-- Partial differentiation commutes with a change of coefficients. -/
@[simp]
theorem pderiv_map {S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    pderiv i (f.map φ) = (pderiv i f).map φ := by
  ext n
  simp only [coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

/-- Setting the variables outside the range of an embedding `e` to zero commutes with the partial
derivative in a variable `e i` of that range. -/
theorem killCompl_pderiv [CommSemiring R] {τ : Type*} (e : τ ↪ σ) (i : τ)
    (f : MvPowerSeries σ R) : killCompl e (pderiv (e i) f) = pderiv i (killCompl e f) := by
  ext n
  simp [coeff_killCompl, coeff_pderiv, Finsupp.embDomain_add, Finsupp.embDomain_single]

/-- The coefficients of an iterated partial derivative:
`[Xⁿ] ∂ᵢᵏ f = (nᵢ + k)(nᵢ + k - 1)⋯(nᵢ + 1) [X^(n + k eᵢ)] f`. -/
theorem coeff_iterate_pderiv [CommSemiring R] (i : σ) (k : ℕ) (f : MvPowerSeries σ R)
    (n : σ →₀ ℕ) :
    coeff n ((pderiv i)^[k] f) = ((n i + k).descFactorial k : R) * coeff (n + single i k) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, add_assoc, ← single_add,
      ← add_assoc (n i), Nat.succ_descFactorial_succ]
    simp only [add_apply, single_eq_same, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- The `k`-th partial derivative in `X i` kills a series of degree less than `k` in `X i`. -/
theorem iterate_pderiv_eq_zero [CommSemiring R] {f : MvPowerSeries σ R} {i : σ} {k : ℕ}
    (h : ∀ n : σ →₀ ℕ, k ≤ n i → coeff n f = 0) : (pderiv i)^[k] f = 0 :=
  ext fun n ↦ by rw [coeff_iterate_pderiv, h _ (by simp), mul_zero, map_zero]

variable [CommSemiring R] [IsAddTorsionFree R]

/-- Over a commutative semiring without additive torsion, the `k`-th partial derivative in `X i`
kills `f` exactly when `f` has degree less than `k` in `X i`: every monomial of `f` in which
`X i` occurs with exponent at least `k` has coefficient zero. -/
theorem iterate_pderiv_eq_zero_iff {f : MvPowerSeries σ R} {i : σ} {k : ℕ} :
    (pderiv i)^[k] f = 0 ↔ ∀ n : σ →₀ ℕ, k ≤ n i → coeff n f = 0 := by
  refine ⟨fun h n hn ↦ ?_, iterate_pderiv_eq_zero⟩
  have := congrArg (coeff (n - single i k)) h
  rwa [map_zero, coeff_iterate_pderiv, tsub_add_cancel_of_le (single_le_iff.mpr hn),
    ← nsmul_eq_mul, nsmul_eq_zero_iff,
    or_iff_left (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by simp))] at this

/-- Over a commutative semiring without additive torsion, a coefficient of the partial derivative
in `X i` vanishes exactly when the corresponding coefficient of `f`, with the exponent of `X i`
raised by one, does. -/
@[simp]
theorem coeff_pderiv_eq_zero_iff {f : MvPowerSeries σ R} {i : σ} {d : σ →₀ ℕ} :
    coeff d (pderiv i f) = 0 ↔ coeff (d + single i 1) f = 0 := by
  rw [coeff_pderiv, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, nsmul_eq_zero_iff,
    or_iff_left (Nat.succ_ne_zero _)]

/-- Over a commutative semiring without additive torsion, `f` has order at least `n + 1` if and
only if its constant coefficient vanishes and each partial derivative has order at least `n`. -/
theorem succ_le_order_iff {f : MvPowerSeries σ R} {n : ℕ∞} :
    n + 1 ≤ f.order ↔
      constantCoeff f = 0 ∧ ∀ i, n ≤ (pderiv i f).order := by
  refine ⟨fun h ↦ ⟨?_, le_order_pderiv h⟩, fun ⟨h0, h⟩ ↦ le_order fun d hd ↦ ?_⟩
  · exact one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by simp) h)
  obtain rfl | hi := eq_or_ne d 0
  · rwa [coeff_zero_eq_constantCoeff_apply]
  obtain ⟨i, hi⟩ := ne_iff.mp hi
  -- Write `d = e + single i 1` and read the coefficient of `X ^ e` in `pderiv i f`.
  obtain ⟨e, rfl⟩ : ∃ e, d = e + single i 1 :=
    ⟨d - single i 1, (sub_add_single_one_cancel hi).symm⟩
  have he : (e.degree : ℕ∞) < n := by
    simpa only [map_add, degree_single, Nat.cast_add, Nat.cast_one,
      ENat.add_lt_add_iff_right ENat.one_ne_top] using hd
  exact coeff_pderiv_eq_zero_iff.mp (coeff_of_lt_order (lt_of_lt_of_le he (h i)))

end MvPowerSeries

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*} [CommRing R] [IsAddTorsionFree R]

/-- Over a ring without additive torsion, a power series vanishes if its partial derivative in
`X i` vanishes and it vanishes at `X i = 0`. -/
theorem eq_zero_of_pderiv_eq_zero_of_subst_eq_zero [DecidableEq σ] {i : σ}
    {f : MvPowerSeries σ R} (h₀ : pderiv i f = 0)
    (h₁ : subst (Function.update (X : σ → MvPowerSeries σ R) i 0) f = 0) : f = 0 := by
  ext n
  by_cases hn : n i = 0
  · simpa [coeff_subst_update_X_zero f hn] using congrArg (coeff n) h₁
  -- the others are read off the vanishing derivative, since `n i` is nonzero
  · have := congrArg (coeff (n - single i 1)) h₀
    rwa [map_zero, coeff_pderiv_eq_zero_iff, sub_add_single_one_cancel hn] at this

/-- Over a ring without additive torsion, a solution of the transport equation
`∂ᵢ f = ∂ⱼ f`, for `i ≠ j`, that vanishes at `X i = 0` vanishes. -/
theorem eq_zero_of_pderiv_eq_pderiv_of_subst_eq_zero [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    {f : MvPowerSeries σ R} (h₀ : pderiv i f = pderiv j f)
    (h₁ : subst (Function.update (X : σ → MvPowerSeries σ R) i 0) f = 0) : f = 0 := by
  ext n
  -- induction on the exponent of `X i`, which the transport equation lowers by one
  induction hk : n i generalizing n with
  | zero => simpa [coeff_subst_update_X_zero f hk] using congrArg (coeff n) h₁
  | succ k ih =>
    have hn : n i ≠ 0 := by lia
    set d := n - single i 1
    have hd : d + single i 1 = n := sub_add_single_one_cancel hn
    have hj : coeff (d + single j 1) f = 0 :=
      ih _ (by simp [d, hij.symm, hk])
    have hdi : d i = k := by simp [d, hk]
    have h : (k + 1) • coeff n f = 0 := by
      simpa [coeff_pderiv, hd, hj, hdi, nsmul_eq_mul, mul_comm] using congrArg (coeff d) h₀
    -- `(k + 1) • coeff n f = 0`, so `coeff n f = 0` by torsion-freeness
    simpa using (nsmul_eq_zero_iff_right k.succ_ne_zero).mp h

end MvPowerSeries

/-! ### The chain rule -/

namespace MvPowerSeries

variable {σ τ R : Type*}

namespace WithPiTopology

/-- **A partial derivative is continuous** for the coefficientwise topology: each coefficient of
`pderiv i f` is a coefficient of `f` times a constant. -/
theorem continuous_pderiv [CommSemiring R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    (i : σ) : Continuous (pderiv (R := R) i : MvPowerSeries σ R → MvPowerSeries σ R) :=
  -- the coefficientwise topology is the product topology, so continuity is coefficientwise
  continuous_pi fun n ↦ by
    simpa only [← coeff_apply, coeff_pderiv] using (continuous_coeff R _).mul_const _

end WithPiTopology

open WithPiTopology in
/-- **The chain rule** for substitution into a multivariate power series:
`∂ᵢ (f ∘ a) = ∑ⱼ (∂ⱼ f ∘ a) · ∂ᵢ aⱼ`. -/
theorem pderiv_subst [CommRing R] [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) (i : τ) :
    pderiv i (subst a f) = ∑ j, subst a (pderiv j f) * pderiv i (a j) := by
  classical
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  revert f
  rw [← funext_iff]
  -- Both sides are continuous in `f`, so it suffices to check the identity on polynomials.
  refine Continuous.ext_on denseRange_toMvPowerSeries
    ((continuous_pderiv i).comp (continuous_subst ha))
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_subst ha).comp (continuous_pderiv j)).mul continuous_const) ?_
  have h0 : subst a (0 : MvPowerSeries σ R) = 0 := by rw [← coe_substAlgHom ha, map_zero]
  have h1 : subst a (1 : MvPowerSeries σ R) = 1 := by rw [← coe_substAlgHom ha, map_one]
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r => simp [h0]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, subst_add ha] at hp hq ⊢
    simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha,
      Derivation.leibniz, smul_eq_mul, subst_add ha] at hp ⊢
    simp [hp, pderiv_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      Pi.single_apply, apply_ite (subst a), h0, h1]

/-- The chain rule for a substitution into series over a coefficient algebra. -/
theorem pderiv_substAlgHom {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (f : MvPowerSeries σ R) (i : τ) :
    pderiv i (substAlgHom ha f) = ∑ j, substAlgHom ha (pderiv j f) * pderiv i (a j) := by
  simp only [substAlgHom_apply_eq_subst_map, pderiv_subst ha, pderiv_map]

end MvPowerSeries

namespace Matrix

/-- The chain rule for linear substitution by `A`: the partial derivative in variable `j`
is the sum of the substituted partial derivatives weighted by column `j` of `A`. -/
theorem pderiv_subst_toMvPolynomial {σ τ R : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    (A : Matrix σ τ R) (f : MvPowerSeries σ R) (j : τ) :
    MvPowerSeries.pderiv j
        (MvPowerSeries.subst (fun i ↦ (A.toMvPolynomial i : MvPowerSeries τ R)) f) =
      ∑ i, A i j •
        MvPowerSeries.subst (fun k ↦ (A.toMvPolynomial k : MvPowerSeries τ R))
          (MvPowerSeries.pderiv i f) := by
  simp only [MvPowerSeries.pderiv_subst A.hasSubst_toMvPolynomial, MvPowerSeries.pderiv_coe,
    A.pderiv_toMvPolynomial, MvPolynomial.coe_C, MvPowerSeries.smul_eq_C_mul, mul_comm]

end Matrix

namespace PowerSeries

/-- **The chain rule** for substitution of a multivariate power series `g` into a one-variable
power series `f`: `∂ᵢ (f ∘ g) = (f' ∘ g) · ∂ᵢ g`. -/
theorem pderiv_subst {τ R : Type*} [CommRing R] {g : MvPowerSeries τ R} (hg : HasSubst g)
    (f : PowerSeries R) (i : τ) :
    MvPowerSeries.pderiv i (subst g f) = subst g (derivative f) * MvPowerSeries.pderiv i g := by
  -- `PowerSeries.derivative` is by definition the partial derivative in the unique variable
  rw [subst_def, MvPowerSeries.pderiv_subst hg.const, Fintype.sum_unique, derivative, subst_def]

end PowerSeries
