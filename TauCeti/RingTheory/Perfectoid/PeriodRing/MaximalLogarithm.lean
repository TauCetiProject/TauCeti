/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.IntegralLogarithm
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMaxPlus
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Logarithm
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.MuPrincipal
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# The cyclotomic period in `A_max`

Let `R` be a `p`-adically complete domain in which `p` is not a unit, and let `ε` be a primitive
compatible system of `p`-power roots of unity in `R`, an element of the tilt. Put `μ = [ε] - 1`. The
image in `A_max(R)` of the period `t = log [ε] ∈ A_cris(R)` is `μ` times a unit. If the kernel of
Fontaine's map `θ : W(R♭) → R` is principal, then `μ`, and hence `t`, is a nonzerodivisor of
`B⁺_max(R)`. Frobenius multiplies `t` by `p`.

## Main results

* `associated_toAMax_tateLogarithm_mu`, `associated_toBMaxPlus_tateLogarithm_mu`: `t` is associated
  to `μ` in `A_max` and in `B⁺_max`.
* `toBMaxPlus_tateLogarithm_mem_nonZeroDivisors`, `toBMaxPlus_tateLogarithm_ne_zero`: `t` is a
  nonzerodivisor of `B⁺_max`, and is not zero there.
* `frobenius_toAMax_tateLogarithm`: `φ(t) = p t` in `A_max`, for the logarithm `t` of any element of
  the Tate module of any `R`.

## Provenance

The nonvanishing of the period corresponds to a result of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`,
Apache 2.0, descending from `grh-lean`, https://github.com/lsernau/grh-lean),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (lines 530-956), which shows it through
the domain `B⁺` and the discrete valuation ring `B_dR⁺`. The proof here uses the unit relation
between `t` and `μ` and the regularity of `μ` instead.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public section

open _root_.WittVector TauCeti.PreTilt

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- Let `x` be an element of the tilt with untilt one and `μ = [x] - 1`. If `ξ = μ / φ⁻¹(μ)` lies in
the kernel of Fontaine's map, then the image of `log [x]` in `A_max` is associated to `μ`. -/
theorem associated_toAMax_logTeichmuller_mu {x : Additive (tateSubgroup R p)}
    (hξ : xi p x.toMul.val.val ∈ RingHom.ker (fontaineTheta R p)) :
    Associated (toAMax p R (ACris.logTeichmuller p x))
      (algebraMap (WittVector p (PreTilt R p)) (AMax p R) (mu p x.toMul.val.val)) := by
  rw [ACris.logTeichmuller_eq_logOneAdd, toAMax_def]
  exact periodPDEnvelopeOfIdeal.associated_completionToMax_logOneAdd_mu hξ _

/-- Two ring homomorphisms from the completed divided-power envelope of `I` to the completion of
`A[I/p]` are equal if they agree on `A`. -/
private theorem ringHom_ext_completionToMax {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (I : Ideal A)
    {f g : periodPDEnvelopeOfIdeal.Completion p I →+* periodMaxEnvelopeOfIdeal.Completion p I}
    (h : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a)) : f = g :=
  periodPDEnvelopeOfIdeal.Completion.ringHom_ext p
    (periodMaxEnvelopeOfIdeal.Completion.isSMulRegular_natCast p I) h

/-- The Frobenius of `A_max` multiplies the image of the integral Tate logarithm by `p`. -/
@[simp]
theorem frobenius_toAMax_tateLogarithm (x : TateModule p (Additive Rˣ)) :
    AMax.frobenius p R (toAMax p R (ACris.tateLogarithm p R x)) =
      p * toAMax p R (ACris.tateLogarithm p R x) := by
  have h : (AMax.frobenius p R : AMax p R →+* AMax p R).comp (toAMax p R : ACris p R →+* AMax p R) =
      (toAMax p R : ACris p R →+* AMax p R).comp (ACris.frobenius p R : ACris p R →+* ACris p R) :=
    ringHom_ext_completionToMax p (RingHom.ker (fontaineTheta R p)) fun w ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, AMax.frobenius_algebraMap,
        ACris.frobenius_algebraMap]
  have hx := RingHom.congr_fun h (ACris.tateLogarithm p R x)
  simpa only [RingHom.comp_apply, RingHom.coe_coe, ACris.frobenius_tateLogarithm, map_mul,
    map_natCast] using hx

section PrimitiveRootSystem

variable [IsDomain R] {ε : PreTilt R p} (hε : PreTilt.IsPrimitiveRootSystem ε)

/-- For a primitive root system `ε`, the image in `A_max` of the period `t = log [ε]` is associated
to `μ = [ε] - 1`. -/
theorem associated_toAMax_tateLogarithm_mu :
    Associated (toAMax p R (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)))
      (algebraMap (WittVector p (PreTilt R p)) (AMax p R) (mu p ε)) := by
  have h := associated_toAMax_logTeichmuller_mu p (x := hε.toTateSubgroup) <| by
    rw [hε.coe_toTateSubgroup]
    exact RingHom.mem_ker.mpr
      (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm)
  rwa [hε.coe_toTateSubgroup, ← ACris.tateLogarithm_tateModuleEquiv] at h

/-- For a primitive root system `ε`, the image in `B⁺_max` of the period `t = log [ε]` is associated
to `μ = [ε] - 1`. -/
theorem associated_toBMaxPlus_tateLogarithm_mu :
    Associated (toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
        (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup))))
      (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) (mu p ε)) := by
  rw [toBMaxPlus_algebraMap, IsScalarTower.algebraMap_apply _ (AMax p R) (BMaxPlus p R)]
  exact (associated_toAMax_tateLogarithm_mu p hε).map _

variable (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- If the kernel of Fontaine's map is principal, the period `t = log [ε]` of a primitive root
system is a nonzerodivisor of `B⁺_max`. -/
theorem toBMaxPlus_tateLogarithm_mem_nonZeroDivisors :
    toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup))) ∈
        nonZeroDivisors (BMaxPlus p R) := by
  obtain ⟨ξ, hξ⟩ := h.principal
  have hμ := periodMaxEnvelopeOfIdeal.Completion.algebraMap_mu_mem_nonZeroDivisors
    (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ)
    (ε.isSMulRegular_xi_of_untilt_ne_one hε.untilt_frobeniusEquiv_symm_ne_one)
  obtain ⟨u, hu⟩ := (associated_toBMaxPlus_tateLogarithm_mu p hε).symm
  rw [← hu]
  exact mul_mem hμ u.isUnit.mem_nonZeroDivisors

/-- If the kernel of Fontaine's map is principal, the period `t = log [ε]` of a primitive root
system is not zero in `B⁺_max`. -/
theorem toBMaxPlus_tateLogarithm_ne_zero :
    toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup))) ≠ 0 := by
  -- `B⁺_max` is not zero, because `θ` maps `A_max` to the domain `R`, in which `p ≠ 0`
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : R) ≠ 0 := hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.neZero'.ne
  have : Nontrivial (AMax p R) :=
    (AMax.theta p (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hp)).domain_nontrivial
  have : Nontrivial (BMaxPlus p R) :=
    (periodMaxEnvelopeOfIdeal.Completion.algebraMap_localizationAway_injective p _).nontrivial
  exact nonZeroDivisors.ne_zero (toBMaxPlus_tateLogarithm_mem_nonZeroDivisors p hε h)

end PrimitiveRootSystem

end TauCeti.Perfectoid.Canonical
