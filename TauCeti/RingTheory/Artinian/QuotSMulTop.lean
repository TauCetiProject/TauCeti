/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.QuotSMulTop

/-!
# Artinian reductions modulo the powers of an element

Let `r` be an element of a commutative ring `R` and `N` an `R`-module. If `N ⧸ r N` is Artinian,
then so is `N ⧸ rⁿ N` for every `n` (`QuotSMulTop.isArtinian_quotient_pow_smul_top`), by induction
along the exact sequences `N ⧸ r N → N ⧸ rⁿ⁺¹ N → N ⧸ rⁿ N`. The `(r)`-adic tower of `N` then
consists of Artinian modules.
-/

public section

open Submodule

open scoped Pointwise

namespace QuotSMulTop

variable {R : Type*} [CommRing R] (r : R) (N : Type*) [AddCommGroup N] [Module R N]

/-- If the reduction of `N` modulo `r` is Artinian, then so are its reductions modulo the powers
of the ideal `(r)`. -/
theorem isArtinian_quotient_pow_smul_top [IsArtinian R (QuotSMulTop r N)] (n : ℕ) :
    IsArtinian R (N ⧸ (Ideal.span {r} ^ n • ⊤ : Submodule R N)) := by
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul]
  induction n with
  | zero =>
    have : Subsingleton (N ⧸ (r ^ 0 • ⊤ : Submodule R N)) := by
      rw [pow_zero, one_smul]
      infer_instance
    infer_instance
  | succ n ih =>
    exact isArtinian_of_range_eq_ker _ _ (LinearMap.exact_iff.1 (exact_mulPow r n)).symm

end QuotSMulTop
