/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing

import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Germ.RingTheory
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Adic completions of pre-valuation rings and ultrapowers

Criteria for principal-adic completions of precomplete `PreValuationRing`s — and in particular of
ultrapowers along ultrafilters below `Filter.atTop` on `ℕ` — to be integral domains and
`PreValuationRing`s (hence `ValuationRing`s).

## Main results

* `AdicCompletion.eval_pow_smul`: evaluation at level `n` vanishes on multiples of `a ^ n`.
* `AdicCompletion.preValuationRing_of_isPrecomplete`: the `I`-adic completion of an `I`-adically
  precomplete `PreValuationRing` is a `PreValuationRing`.
* `AdicCompletion.isDomain_of_preValuationRing`: the `(a)`-adic completion of an `a`-regular,
  `(a)`-adically precomplete `PreValuationRing` with `¬ a ∣ 1` is an integral domain.
* `AdicCompletion.isDomain_ultrafilter_germ`: for an `a`-regular `PreValuationRing` `R` with
  `¬ a ∣ 1` and an ultrafilter `u ≤ Filter.atTop` on `ℕ`, the `(a)`-adic completion of
  `(u : Filter ℕ).Germ R` is an integral domain and a `PreValuationRing`.

## Provenance

Adapted and generalized from `New.Variety.isCell_principalCompletion` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `b504dd34faadc6232ff7f2655016741b82a431ec`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter

namespace AdicCompletion

section Eval

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Evaluation at level `n` of the `(a)`-adic completion vanishes on `a ^ n • x`. -/
theorem eval_pow_smul (a : R) (n : ℕ) (x : AdicCompletion (Ideal.span {a}) M) :
    AdicCompletion.eval (Ideal.span {a}) M n (a ^ n • x) = 0 := by
  rw [map_smul]
  induction AdicCompletion.eval (Ideal.span {a}) M n x using Submodule.Quotient.induction_on with
  | _ m =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul]
    exact ⟨m, trivial, rfl⟩

end Eval

section ValuationRing

variable {R : Type*} [CommRing R]

/-- The `I`-adic completion of an `I`-adically precomplete `PreValuationRing` is a
`PreValuationRing`. -/
theorem preValuationRing_of_isPrecomplete [PreValuationRing R] (I : Ideal R)
    [IsPrecomplete I R] : PreValuationRing (AdicCompletion I R) :=
  (AdicCompletion.of_surjective I R).preValuationRing (algebraMap R (AdicCompletion I R)).toMulHom

/-- If `R` is a `PreValuationRing` that is `a`-torsion-free, `(a)`-adically precomplete, and has
`¬ a ∣ 1`, then `AdicCompletion (Ideal.span {a}) R` is an integral domain. -/
theorem isDomain_of_preValuationRing [PreValuationRing R] {a : R}
    (hreg : IsSMulRegular R a) (hnu : ¬ a ∣ 1) [IsPrecomplete (Ideal.span {a}) R] :
    IsDomain (AdicCompletion (Ideal.span {a}) R) := by
  have : PreValuationRing (AdicCompletion (Ideal.span {a}) R) :=
    preValuationRing_of_isPrecomplete (Ideal.span {a})
  have : Nontrivial (AdicCompletion (Ideal.span {a}) R) := by
    refine nontrivial_of_ne 1 0 fun h10 ↦ hnu ?_
    have hev : AdicCompletion.eval (Ideal.span {a}) R 1 1 = 0 := by
      simpa using congrArg (AdicCompletion.eval (Ideal.span {a}) R 1) h10
    simpa [Ideal.mem_span_singleton] using (Submodule.Quotient.mk_eq_zero _).mp hev
  have : NoZeroDivisors (AdicCompletion (Ideal.span {a}) R) := by
    refine ⟨fun {x y} hxy ↦ or_iff_not_imp_right.mpr fun hy ↦ AdicCompletion.ext fun n ↦ ?_⟩
    obtain ⟨d, hd | hd⟩ := PreValuationRing.cond (algebraMap R _ a ^ n) x
    · have hsmul : x = a ^ n • d := by rw [Algebra.smul_def, map_pow, hd]
      rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, hsmul, eval_pow_smul]
      simp
    · exfalso
      refine hy <| (hreg.adicCompletion.pow n) ?_
      have hzero : a ^ n • y = 0 := calc
        a ^ n • y = algebraMap R _ a ^ n * y := by rw [Algebra.smul_def, map_pow]
        _ = x * d * y := by rw [hd]
        _ = x * y * d := mul_right_comm x d y
        _ = 0 := by simp [hxy]
      simpa using hzero
  exact NoZeroDivisors.to_isDomain _

/-- For any `a`-torsion-free `PreValuationRing` `R` with `¬ a ∣ 1` and any ultrafilter `u` on `ℕ`
with `(u : Filter ℕ) ≤ Filter.atTop`, the `(a)`-adic completion of `(u : Filter ℕ).Germ R` is an
integral domain and a `PreValuationRing` (hence a `ValuationRing`). -/
theorem isDomain_ultrafilter_germ [PreValuationRing R] {a : R}
    (hreg : IsSMulRegular R a) (hnu : ¬ a ∣ 1) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    IsDomain (AdicCompletion (Ideal.span {(Filter.Germ.const (l := (u : Filter ℕ)) a)})
      ((u : Filter ℕ).Germ R)) ∧
    PreValuationRing (AdicCompletion (Ideal.span {(Filter.Germ.const (l := (u : Filter ℕ)) a)})
      ((u : Filter ℕ).Germ R)) := by
  let a' : (u : Filter ℕ).Germ R := Filter.Germ.const a
  have : IsPrecomplete (Ideal.span {a'}) ((u : Filter ℕ).Germ R) :=
    Filter.Germ.isPrecomplete_span_singleton_of_le_atTop hu a'
  have hreg' : IsSMulRegular ((u : Filter ℕ).Germ R) a' :=
    (IsRegular.germ_const (l := (u : Filter ℕ))
      ⟨hreg, fun _ _ h ↦ hreg (by simpa [mul_comm] using h)⟩).left
  have hnu' : ¬ a' ∣ 1 := by
    rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep g
    obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hg).exists
    exact hnu ⟨f k, by simpa using hk⟩
  exact ⟨isDomain_of_preValuationRing hreg' hnu',
    preValuationRing_of_isPrecomplete (Ideal.span {a'})⟩

end ValuationRing

end AdicCompletion
