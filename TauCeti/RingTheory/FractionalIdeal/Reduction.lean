/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.RingTheory.Ideal.Reduction

/-!
# Reductions of invertible ideals

An invertible ideal admits no proper reduction, since one can cancel its powers.
Consequently, if `a ^ n ∣ b ^ n` for some positive `n` but `a ∤ b`, then `(a, b)` cannot be
invertible. Indeed, `b` is integral over `(a)`, so `(a)` is a proper reduction of `(a, b)`
by `Ideal.isReductionOf_sup_span_singleton`.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] {S : Submonoid R} {K : Type*} [CommRing K]
  [Algebra R K] [FaithfulSMul R K]

/-- A reduction of an ideal invertible in a faithful algebra is the whole ideal. -/
theorem IsReductionOf.eq_of_isUnit_coeIdeal {J I : Ideal R} (h : J.IsReductionOf I)
    (hI : IsUnit (I : FractionalIdeal S K)) : J = I := by
  obtain ⟨n, hn⟩ := h.exists_pow_add_eq
  have heq : (I : FractionalIdeal S K) = J := by
    apply (hI.pow n).mul_left_inj.mp
    have hmul := hn 1
    rw [pow_one, pow_succ'] at hmul
    simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow] using
      congrArg (fun L : Ideal R ↦ (L : FractionalIdeal S K)) hmul
  apply Submodule.map_injective_of_injective (f := Algebra.linearMap R K)
    (FaithfulSMul.algebraMap_injective R K)
  simpa only [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule] using
    congrArg (fun L : FractionalIdeal S K ↦ (L : Submodule R K)) heq.symm

/-- If `a ^ n ∣ b ^ n` for a positive `n` but `a ∤ b`, then `(a, b)` is not invertible
as a fractional ideal in any faithful algebra. -/
theorem not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow {a b : R} {n : ℕ}
    (hn : n ≠ 0) (hpow : a ^ n ∣ b ^ n) (h : ¬ a ∣ b) :
    ¬ IsUnit ((span {a, b} : Ideal R) : FractionalIdeal S K) := by
  have hred : (span {a}).IsReductionOf (span {a, b}) := by
    rw [span_insert]
    apply isReductionOf_sup_span_singleton
    apply mem_integralClosure_iff.mp
    exact mem_integralClosure_of_pow_mem_pow hn (by
      rw [span_singleton_pow, mem_span_singleton]
      exact hpow)
  exact fun hu ↦ h (span_pair_eq_span_left_iff_dvd.mp (hred.eq_of_isUnit_coeIdeal hu).symm)

end Ideal
