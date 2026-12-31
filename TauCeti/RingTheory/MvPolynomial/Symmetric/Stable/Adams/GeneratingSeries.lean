/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The second Adams operation on the complete homogeneous symmetric functions

Let `H(t) = ∑ₙ hₙ tⁿ` be the generating series of the complete homogeneous symmetric functions over
a commutative ring, and let `ψ₂` be the Adams operation `xᵢ ↦ xᵢ²`. In finitely many variables
`H(t) = ∏ᵢ (1 - xᵢ t)⁻¹`, so that `H(t) H(-t) = ∏ᵢ (1 - xᵢ² t²)⁻¹`. This is the series
`∑ₙ ψ₂(hₙ) t²ⁿ`, so `ψ₂(hₙ)` is the alternating sum of the products `hᵢ hⱼ` with `i + j = 2 n`.

## Main results

* `TauCeti.SymmetricFunction.hsymmSeries_mul_rescale_neg_one_hsymmSeries`:
  `H(t) H(-t) = ∑ₙ ψ₂(hₙ) t²ⁿ`.
* `TauCeti.SymmetricFunction.adams_two_of_stableHsymm`: `ψ₂(hₙ) = ∑_{i + j = 2 n} (-1)ʲ hᵢ hⱼ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, for the generating series, and Section 8, for the plethysm `p₂ ∘ f = ψ₂(f)`.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open Finset DirectSum
open scoped PowerSeries

variable (R : Type*) [CommRing R]

/-- **`H(t) H(-t) = H'(t²)` at a finite family of values** `ψ`, where `H'` is the generating series
of the `hₙ` at the squares `ψᵢ²`: both sides are the inverse of `∏ᵢ (1 - ψᵢ² t²)`. -/
private theorem mk_aeval_hsymm_mul_rescale_neg_one {σ S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing S] [Algebra R S] (ψ : σ → S) :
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

/-- **`H(t) H(-t) = ∑ₙ ψ₂(hₙ) t²ⁿ`**: in finitely many variables both sides are the inverse of
`∏ᵢ (1 - xᵢ² t²)`. -/
theorem hsymmSeries_mul_rescale_neg_one_hsymmSeries :
    hsymmSeries R * PowerSeries.rescale (-1) (hsymmSeries R) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.map (adams R 2 : _ →+* _) (hsymmSeries R)) := by
  refine PowerSeries.ext fun n => ext_specialization fun d => ?_
  let φ : SymmetricFunction R →+* MvPolynomial (Fin d) R := specialization R d
  let H (f : Fin d → MvPolynomial (Fin d) R) : (MvPolynomial (Fin d) R)⟦X⟧ :=
    PowerSeries.mk fun n => MvPolynomial.aeval f (MvPolynomial.hsymm (Fin d) R n)
  have hH : PowerSeries.map φ (hsymmSeries R) = H MvPolynomial.X := by
    ext1 k
    simp [φ, H, specialization_of, MvPolynomial.aeval_X_left]
  have hψ : PowerSeries.map φ (PowerSeries.map (adams R 2 : _ →+* _) (hsymmSeries R)) =
      H fun i => MvPolynomial.X i ^ 2 := by
    ext1 k
    simp [φ, H, specialization_of, MvPolynomial.expand]
  -- The rescaling `t ↦ -t` commutes with specialization.
  have hrescale : PowerSeries.map φ (PowerSeries.rescale (-1) (hsymmSeries R)) =
      PowerSeries.rescale (-1) (H MvPolynomial.X) := by
    simpa [hH] using (PowerSeries.rescale_map φ (-1) (hsymmSeries R)).symm
  have hmap : PowerSeries.map φ (hsymmSeries R * PowerSeries.rescale (-1) (hsymmSeries R)) =
      PowerSeries.map φ (PowerSeries.expand 2 two_ne_zero
        (PowerSeries.map (adams R 2 : _ →+* _) (hsymmSeries R))) := by
    rw [map_mul, hrescale, PowerSeries.map_expand, hH, hψ,
      mk_aeval_hsymm_mul_rescale_neg_one]
  simpa only [PowerSeries.coeff_map, φ, RingHom.coe_coe] using congrArg (PowerSeries.coeff n) hmap

/-- **`ψ₂(hₙ) = ∑_{i + j = 2 n} (-1)ʲ hᵢ hⱼ`**, the coefficient of `t²ⁿ` in
`TauCeti.SymmetricFunction.hsymmSeries_mul_rescale_neg_one_hsymmSeries`. -/
theorem adams_two_of_stableHsymm (n : ℕ) :
    adams R 2 (of _ n (stableHsymm R n)) =
      ∑ p ∈ antidiagonal (2 * n), (-1) ^ p.2 *
        (of _ p.1 (stableHsymm R p.1) * of _ p.2 (stableHsymm R p.2)) := by
  have h := congrArg (PowerSeries.coeff (2 * n)) (hsymmSeries_mul_rescale_neg_one_hsymmSeries R)
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, coeff_hsymmSeries,
    PowerSeries.coeff_mul] at h
  refine h.symm.trans (sum_congr rfl fun p _ => ?_)
  rw [PowerSeries.coeff_rescale, coeff_hsymmSeries, coeff_hsymmSeries, mul_left_comm]

end SymmetricFunction

end TauCeti
