/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCris

import TauCeti.RingTheory.Perfectoid.PeriodRing.MaximalLogarithm

/-!
# The map `A_inf[1/μ] → B_cris`

Let `R` be a `p`-adically complete domain in which `p` is not a unit, let `ε` be a primitive
compatible system of `p`-power roots of unity in the tilt of `R`, and let `μ = [ε] - 1`. The period
`t = log [ε]` of `B⁺_cris` is divisible by `μ`: in `A_max` the two are associated, and the Frobenius
factorization `A_max → A_cris` carries this to a divisibility in `B⁺_cris`. If the kernel of
Fontaine's map is principal, `t` is a unit of `B_cris`. So `μ` is a unit of `B_cris`, and
`A_inf → B_cris` extends to `A_inf[1/μ]`.

## Main definitions

* `BCris.ofAwayMu p h hε`: the map `A_inf[1/μ] → B_cris`.

## Main results

* `BCrisPlus.algebraMap_mu_dvd_logTeichmuller`, `BCrisPlus.algebraMap_mu_dvd_tateLogarithm`: `μ`
  divides `t` in `B⁺_cris`.
* `BCris.isUnit_algebraMap_mu`: `μ` is a unit of `B_cris`.
* `BCris.eq_ofAwayMu`: the map `A_inf[1/μ] → B_cris` is the only map of `A_inf`-algebras.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS **128**
  (2018), §§1.2 and 4.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public section

open _root_.WittVector TauCeti.PreTilt

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

namespace BCrisPlus

/-- Let `x` be an element of the tilt with untilt one and `μ = [x] - 1`. If `ξ = μ / φ⁻¹(μ)` lies in
the kernel of Fontaine's map, then `μ` divides `log [x]` in `B⁺_cris`. -/
theorem algebraMap_mu_dvd_logTeichmuller {x : Additive (tateSubgroup R p)}
    (hξ : xi p x.toMul.val.val ∈ RingHom.ker (fontaineTheta R p)) :
    algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) (mu p x.toMul.val.val) ∣
      algebraMap (ACris p R) (BCrisPlus p R) (ACris.logTeichmuller p x) := by
  -- apply the Frobenius factorization `A_max → A_cris` to `μ ∣ log [x]` in `A_max`
  have h := map_dvd (frobeniusToACris p R) (associated_toAMax_logTeichmuller_mu p hξ).symm.dvd
  rw [frobeniusToACris_algebraMap, frobeniusToACris_toAMax, ACris.frobenius_logTeichmuller,
    map_nsmul, nsmul_eq_mul, ← _root_.WittVector.frobeniusEquiv_apply, frobeniusEquiv_mu_eq_xiTilde_mul,
    map_mul] at h
  -- `μ` divides `φ(μ)`, and `p` is a unit of `B⁺_cris`
  have h' := map_dvd (algebraMap (ACris p R) (BCrisPlus p R)) ((dvd_mul_left _ _).trans h)
  have hp : IsUnit (algebraMap (ACris p R) (BCrisPlus p R) p) :=
    IsLocalization.Away.algebraMap_isUnit (p : ACris p R)
  rwa [map_mul, hp.dvd_mul_left, ← IsScalarTower.algebraMap_apply] at h'

/-- For a primitive root system `ε`, the element `μ = [ε] - 1` divides the period `t = log [ε]` in
`B⁺_cris`. -/
theorem algebraMap_mu_dvd_tateLogarithm [IsDomain R] {ε : PreTilt R p}
    (hε : PreTilt.IsPrimitiveRootSystem ε) :
    algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) (mu p ε) ∣
      algebraMap (ACris p R) (BCrisPlus p R)
        (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)) := by
  have h := algebraMap_mu_dvd_logTeichmuller p (x := hε.toTateSubgroup) <| by
    rw [hε.coe_toTateSubgroup]
    exact RingHom.mem_ker.mpr
      (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm)
  rwa [hε.coe_toTateSubgroup, ← ACris.tateLogarithm_tateModuleEquiv] at h

end BCrisPlus

namespace BCris

variable [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal) {ε : PreTilt R p}
  (hε : PreTilt.IsPrimitiveRootSystem ε)

include h hε in
/-- For a primitive root system `ε`, the element `μ = [ε] - 1` is a unit of `B_cris`. -/
theorem isUnit_algebraMap_mu :
    IsUnit (algebraMap (WittVector p (PreTilt R p)) (BCris p R) (mu p ε)) := by
  rw [IsScalarTower.algebraMap_apply _ (BCrisPlus p R)]
  exact isUnit_of_dvd_unit (map_dvd _ (BCrisPlus.algebraMap_mu_dvd_tateLogarithm p hε))
    (isUnit_algebraMap (BCrisPlus.algebraMap_tateLogarithm_mem_periodLine p _)
      (algebraMap_tateLogarithm_ne_zero p h hε))

/-- The map `A_inf[1/μ] → B_cris` of `A_inf`-algebras, for `μ = [ε] - 1` and a primitive root system
`ε`. -/
noncomputable def ofAwayMu :
    Localization.Away (mu p ε) →ₐ[WittVector p (PreTilt R p)] BCris p R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (mu p ε))
    (f := Algebra.ofId (WittVector p (PreTilt R p)) (BCris p R)) <| by
      rintro ⟨_, n, rfl⟩
      simpa only [Algebra.ofId_apply, map_pow] using (isUnit_algebraMap_mu p h hε).pow n

/-- `ofAwayMu` is the only map `A_inf[1/μ] → B_cris` of `A_inf`-algebras. -/
theorem eq_ofAwayMu (f : Localization.Away (mu p ε) →ₐ[WittVector p (PreTilt R p)] BCris p R) :
    f = ofAwayMu p h hε :=
  IsLocalization.algHom_ext (Submonoid.powers (mu p ε)) (Algebra.ext_id _ _ _)

end BCris

end TauCeti.Perfectoid.Canonical
