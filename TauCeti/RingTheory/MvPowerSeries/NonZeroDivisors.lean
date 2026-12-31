/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.InitialSegment
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Non-zero-divisors of multivariate power series

Mathlib shows that a *single* variable is a non-zero-divisor over an arbitrary semiring
(`MvPowerSeries.X_mem_nonZeroDivisors`), and that `MvPowerSeries σ R` inherits `NoZeroDivisors`
from `R`. Between those lies a gap: over a ring that *has* zero divisors, is `X i - X j` still
regular? It is, and this file proves it. It also records that power series over a domain form a
domain, the multivariate analogue of Mathlib's instance for `PowerSeries`; subrings of power
series, such as Tate algebras, then inherit `IsDomain` from Mathlib's subring instance.

Over a noetherian commutative ring, polynomials that are non-zero-divisors remain
non-zero-divisors as power series. This lets us cancel polynomial denominators in equations
for rational power series.

## Main results

* `MvPowerSeries.X_sub_X_mem_nonZeroDivisors`: for `i ≠ j`, the difference `X i - X j` is a
  non-zero-divisor of `MvPowerSeries σ R` over an arbitrary ring.
* `MvPowerSeries.isDomain_of_isDomain`: a semiring whose power series ring is a domain is
  a domain.
* `MvPolynomial.coe_mem_nonZeroDivisors` shows that over a noetherian commutative ring,
  a regular polynomial remains regular as a power series.
* `MvPowerSeries.prime_X`: over a domain, the variables are prime, the multivariate analogue of
  Mathlib's `PowerSeries.prime_X`.

## Implementation notes

The proof of `MvPowerSeries.X_sub_X_mem_nonZeroDivisors` uses coefficient recursion
without cancelling in `R`. Reading `f * (X i - X j) = 0` at the exponent `d + single i 1` gives
`coeff d f = coeff (d + single i 1 - single j 1) f` when `d j ≠ 0`, and `coeff d f = 0` when
`d j = 0`, since the `X j` term is then absent for degree reasons. Each step lowers the
`j`-exponent by one, so induction on `d j` walks every coefficient down to that base case.

For `MvPolynomial.coe_mem_nonZeroDivisors`, we restrict to finite sets of variables containing
those of the polynomial and use flatness of the adic completion in each finite set.
-/

public section

namespace MvPowerSeries

open Finsupp nonZeroDivisors

variable {σ R : Type*}

/-- Power series in any set of variables over a domain form a domain. -/
instance [Ring R] [IsDomain R] : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

variable (σ) in
/-- A semiring `R` is a domain as soon as its power series ring is: the constant-coefficient
embedding `C` is injective. This is the converse of the `IsDomain (MvPowerSeries σ R)` instance. -/
theorem isDomain_of_isDomain [Semiring R] [IsDomain (MvPowerSeries σ R)] : IsDomain R :=
  Function.Injective.isDomain (C (σ := σ) (R := R)) C_injective

/-- **The difference of two distinct variables is a non-zero-divisor**, over an arbitrary ring:
`f * (X i - X j) = 0` forces `f = 0`, with no hypothesis on `R`.

Compare `MvPowerSeries.X_mem_nonZeroDivisors`, the same statement for a single variable, and the
`NoZeroDivisors (MvPowerSeries σ R)` instance, which requires `R` to have no zero divisors. -/
theorem X_sub_X_mem_nonZeroDivisors [Ring R] {i j : σ} (hij : i ≠ j) :
    X i - X j ∈ (MvPowerSeries σ R)⁰ := by
  classical
  have main (f : MvPowerSeries σ R) (hf : f * (X i - X j) = 0) : f = 0 := by
    suffices H : ∀ n (d : σ →₀ ℕ), d j = n → coeff d f = 0 from
      ext fun d ↦ by simpa using H (d j) d rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      have hji : single j 1 ≤ d + single i 1 ↔ d j ≠ 0 := by
        simp [single_le_iff, single_eq_of_ne (Ne.symm hij), Nat.one_le_iff_ne_zero]
      have key := congr(coeff (d + single i 1) $hf)
      rw [mul_sub, map_sub, X, X, coeff_mul_monomial, coeff_mul_monomial, map_zero] at key
      simp only [le_add_self, ite_true, add_tsub_cancel_right, mul_one] at key
      rcases n with _ | n
      · simpa [hji, hd] using key
      · simp only [hji.mpr (by simp [hd]), ite_true, sub_eq_zero] at key
        refine key.trans (ih n n.lt_succ_self _ ?_)
        simp [tsub_apply, single_eq_of_ne (Ne.symm hij), hd]
  -- `X i - X j` is central, so cancelling it on the right also cancels it on the left
  have hcomm (f : MvPowerSeries σ R) : Commute f (X i - X j) :=
    (f.commute_X i).sub_right (f.commute_X j)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun f hf ↦ main f ((hcomm f).eq.trans hf), main⟩

/-- **Variables are prime.** Over a domain `R`, each variable `X i` is a prime element of
`MvPowerSeries σ R`: setting `X i` to zero is a ring endomorphism whose kernel is `(X i)`. -/
theorem prime_X [CommRing R] [IsDomain R] (i : σ) : Prime (X i : MvPowerSeries σ R) := by
  classical
  -- `e` sets the variable `i` to zero, and `X i ∣ f` exactly when `e f = 0`.
  set e := rescale (({i}ᶜ : Set σ).indicator (1 : σ → R))
  have hdvd (f : MvPowerSeries σ R) : X i ∣ f ↔ e f = 0 := by
    rw [X_dvd_iff, MvPowerSeries.ext_iff]
    simp [e, or_iff_not_imp_left]
  refine ⟨nonZeroDivisors.ne_zero X_mem_nonZeroDivisors,
    fun h ↦ by simpa using (isUnit_iff_constantCoeff.1 h).ne_zero, fun f g h ↦ ?_⟩
  rw [hdvd, map_mul] at h
  rw [hdvd, hdvd]
  exact mul_eq_zero.1 h

/-- Over a noetherian commutative ring, a non-zero-divisor of `MvPolynomial σ R` remains a
non-zero-divisor of `MvPowerSeries σ R` for any type of variables `σ`. -/
theorem _root_.MvPolynomial.coe_mem_nonZeroDivisors {σ R : Type*} [CommRing R]
    [IsNoetherianRing R] {Q : MvPolynomial σ R} (hQ : Q ∈ nonZeroDivisors (MvPolynomial σ R)) :
    (Q : MvPowerSeries σ R) ∈ nonZeroDivisors (MvPowerSeries σ R) := by
  -- Restrict to finite sets containing the variables of Q, where the adic completion is flat.
  classical
  refine mem_nonZeroDivisors_iff_left.mpr fun F h ↦ ?_
  let e (s : Finset σ) := Function.Embedding.subtype (· ∈ Q.vars ∪ s)
  refine ext_killCompl e (fun s ↦ ⟨s, fun i hi ↦ ⟨⟨i, Finset.mem_union_right _ hi⟩, rfl⟩⟩)
    fun s ↦ ?_
  obtain ⟨q, hq⟩ := Q.exists_rename_eq_of_vars_subset_range (e s) (e s).injective
    (fun i hi ↦ ⟨⟨i, Finset.mem_union_left _ hi⟩, rfl⟩)
  have hreg := mem_nonZeroDivisors_of_injective (MvPolynomial.rename_injective _ (e s).injective)
    (hq.symm ▸ hQ : MvPolynomial.rename (e s) q ∈ nonZeroDivisors _)
  let τ := ↥(Q.vars ∪ s)
  have : Module.Flat (MvPolynomial τ R) (MvPowerSeries τ R) :=
    Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv τ R).toLinearEquiv
  have hc : (q : MvPowerSeries τ R) ∈ nonZeroDivisors (MvPowerSeries τ R) := by
    have he : algebraMap (MvPolynomial τ R) (MvPowerSeries τ R) q = ↑q := by
      rw [algebraMap_apply', Algebra.algebraMap_self, map_id, RingHom.id_apply]
    rw [← he]
    exact Module.Flat.algebraMap_mem_nonZeroDivisors hreg
  rw [← hq, ← rename_coe] at h
  rw [map_zero]
  apply (mul_left_mem_nonZeroDivisors_eq_zero_iff hc).mp
  simpa only [map_mul, killCompl_rename_app, map_zero] using congrArg (killCompl (e s)) h

end MvPowerSeries
