/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The product `H(t) H(-t)` at a finite family of values

The generating series `H(t) = ∑ₙ hₙ(ψ) tⁿ` of the complete homogeneous symmetric polynomials at a
finite family `ψ` of elements of a commutative ring is the inverse of `∏ᵢ (1 - ψᵢ t)`. Hence
`H(t) H(-t)` is the inverse of `∏ᵢ (1 - ψᵢ² t²)`, which is the generating series at the squares
`ψᵢ²`, evaluated at `t²`.

## Main results

* `TauCeti.mk_aeval_hsymm_mul_rescale_neg_one`: `H(t) H(-t) = ∑ₙ hₙ(ψ²) t²ⁿ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, for the generating series.
-/

public section

open Finset
open scoped PowerSeries

namespace TauCeti

/-- **`H(t) H(-t) = H'(t²)` at a finite family of values** `ψ`, where `H'` is the generating series
of the `hₙ` at the squares `ψᵢ²`: both sides are the inverse of `∏ᵢ (1 - ψᵢ² t²)`. -/
theorem mk_aeval_hsymm_mul_rescale_neg_one {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommRing S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) *
        PowerSeries.rescale (-1)
          (PowerSeries.mk fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) =
      PowerSeries.expand 2 two_ne_zero
        (PowerSeries.mk fun n =>
          MvPolynomial.aeval (fun i => ψ i ^ 2) (MvPolynomial.hsymm σ R n)) := by
  -- The inverses of the three series.
  have h₁ := mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) ψ
  have h₂ := congrArg (PowerSeries.rescale (-1)) h₁
  have h₃ := congrArg (PowerSeries.expand 2 two_ne_zero)
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) fun i => ψ i ^ 2)
  simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.rescale_neg_one_X,
    PowerSeries.rescale_C, PowerSeries.expand_C, PowerSeries.expand_X] at h₂ h₃
  have hprod : ∏ i, (1 - PowerSeries.C (ψ i ^ 2) * PowerSeries.X ^ 2 : S⟦X⟧) =
      (∏ i, (1 - PowerSeries.C (ψ i) * PowerSeries.X)) *
        ∏ i, (1 - PowerSeries.C (ψ i) * -PowerSeries.X) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow]
    ring
  refine left_inv_eq_right_inv (a := ∏ i, (1 - PowerSeries.C (ψ i ^ 2) * PowerSeries.X ^ 2 : S⟦X⟧))
    ?_ ((mul_comm _ _).trans h₃)
  rw [hprod, mul_mul_mul_comm, h₁, h₂, one_mul]

end TauCeti
