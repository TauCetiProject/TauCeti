/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Regular.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Reducing a free module modulo a scalar, over a base ring

Let `M` be a free module over a commutative ring `R` and `r : R`. Mathlib shows that `M ⧸ r M`
is free over `R ⧸ (r)`, being its base change. If moreover `R` is an `A`-algebra over which
`R ⧸ (r)` is free, then `M ⧸ r M` is free over `A`, of rank `rank_R M · rank_A (R ⧸ (r))`.

For example, for the Iwasawa algebra `R = O⟦X⟧` and a distinguished polynomial `r` of degree `d`,
`R ⧸ (r)` is free of rank `d` over `O`, so the reduction modulo `r` of a free `O⟦X⟧`-module of rank
`m` is free of rank `m d` over `O`.

## Main results

* `QuotSMulTop.free_of_free`: `M ⧸ r M` is free over `A` when `M` is free over `R` and
  `R ⧸ (r)` is free over `A`.
* `QuotSMulTop.finrank_eq_mul`: its rank over `A` is `finrank R M * finrank A (R ⧸ (r))`.
-/

public section

namespace QuotSMulTop

variable {R : Type*} [CommRing R] (r : R) {M : Type*} [AddCommGroup M] [Module R M]
  {A : Type*} [CommRing A] [Algebra A R] [Module A M] [IsScalarTower A R M]

/-- If `M` is free over `R` and `R ⧸ (r)` is free over `A`, then `M ⧸ r M` is free over `A`. -/
theorem free_of_free [Module.Free R M] [Module.Free A (R ⧸ Ideal.span {r})] :
    Module.Free A (QuotSMulTop r M) :=
  .trans (S := R ⧸ Ideal.span {r})

/-- If `M` is free over `R` and `R ⧸ (r)` is free over `A`, then `M ⧸ r M` has rank
`finrank R M * finrank A (R ⧸ (r))` over `A`. -/
theorem finrank_eq_mul [Module.Free R M] [Module.Free A (R ⧸ Ideal.span {r})] :
    Module.finrank A (QuotSMulTop r M) =
      Module.finrank R M * Module.finrank A (R ⧸ Ideal.span {r}) := by
  cases subsingleton_or_nontrivial A
  · -- Over the zero ring every module has `finrank` one, by Mathlib's convention.
    have : Subsingleton R := Module.subsingleton A R
    simp
  cases subsingleton_or_nontrivial (R ⧸ Ideal.span {r})
  · have : Subsingleton (QuotSMulTop r M) := Module.subsingleton (R ⧸ Ideal.span {r}) _
    simp [Module.finrank_zero_of_subsingleton]
  have : Nontrivial R := (Ideal.Quotient.mk (Ideal.span {r})).domain_nontrivial
  rw [← Module.finrank_mul_finrank A (R ⧸ Ideal.span {r}) (QuotSMulTop r M),
    ((equivQuotTensor r M).extendScalarsOfSurjective Ideal.Quotient.mk_surjective).finrank_eq,
    Module.finrank_baseChange, mul_comm]

end QuotSMulTop
