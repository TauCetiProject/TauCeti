/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.AwayPeriod

import TauCeti.RingTheory.Perfectoid.AMax.MuUnit

/-!
# The map `A_inf[1/μ] → B_cris`

Let `S` be a perfect ring of characteristic `p`, `ε ∈ S`, `μ = [ε] - 1` and `t = log[ε]` the
cyclotomic period of `B⁺_cris` (`TauCeti.Perfectoid.bCrisPlusPeriod`). Then `μ` divides `t` in
`B⁺_cris`, so `μ` becomes a unit in `B_cris = B⁺_cris[1/t]`
(`TauCeti.Perfectoid.BCrisAwayPeriod`), and the canonical map `A_inf → B_cris` extends to
`A_inf[1/μ] → B_cris`. No hypothesis on `ε` is needed; for `ε = 1` both `μ` and `t` vanish and
`B_cris` is the zero ring.

## Main definitions

* `TauCeti.Perfectoid.BCrisAwayPeriod.ofAwayMu`: the map `A_inf[1/μ] → B_cris`.

## Main results

* `TauCeti.Perfectoid.algebraMap_mu_dvd_bCrisPlusPeriod`: `μ ∣ t` in `B⁺_cris`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.isUnit_algebraMap_mu`: `μ` is a unit of `B_cris`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.eq_ofAwayMu`: `A_inf[1/μ] → B_cris` is the only map of
  `W(S)`-algebras.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §§1.2 and 4.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2: `B_cris = B⁺_cris[1/t]`.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)

/-- `μ = [ε] - 1` divides the cyclotomic period `t = log[ε]` of `B⁺_cris`. -/
theorem algebraMap_mu_dvd_bCrisPlusPeriod :
    algebraMap W (Localization.Away (p : Dhat)) (mu p ε) ∣ bCrisPlusPeriod p ε := by
  -- In `B⁺_max`, `μ u = t` for a unit `u`; apply `B⁺_max → B⁺_cris`, which is Frobenius.
  obtain ⟨u, hu⟩ := (associated_toBMaxPlus_bCrisPlusPeriod_mu p ε).symm
  have hμ : toBMaxPlus p ε (algebraMap W (Localization.Away (p : Dhat)) (mu p ε)) =
      algebraMap W (BMaxPlus p ε) (mu p ε) := by
    rw [IsScalarTower.algebraMap_apply W Dhat (Localization.Away (p : Dhat)), toBMaxPlus_algebraMap,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε)]
  have hφ : _root_.WittVector.frobenius (mu p ε) = xiTilde p ε * mu p ε :=
    (congrFun (_root_.WittVector.frobeniusEquiv_apply p S) _).symm.trans
      (frobeniusEquiv_mu_eq_xiTilde_mul p ε)
  have h := congrArg (frobeniusToBCrisPlus p ε) hu
  rw [map_mul, ← hμ, frobeniusToBCrisPlus_toBMaxPlus, frobeniusToBCrisPlus_toBMaxPlus,
    awayNatCastMap_wittFrobenius_bCrisPlusPeriod, IsScalarTower.algebraMap_apply W Dhat,
    Localization.awayNatCastMap_algebraMap, periodPDEnvelopeCompletion.wittFrobenius_algebraMap,
    hφ, map_mul, map_mul, ← IsScalarTower.algebraMap_apply W Dhat,
    ← IsScalarTower.algebraMap_apply W Dhat] at h
  -- `p t = ξ' μ φ(u)`, and `p` is a unit of `B⁺_cris`.
  have hp : IsUnit (p : Localization.Away (p : Dhat)) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : Dhat)) (p : Dhat)
  exact hp.dvd_mul_left.mp ⟨algebraMap W _ (xiTilde p ε) * frobeniusToBCrisPlus p ε u,
    h.symm.trans (by ring)⟩

namespace BCrisAwayPeriod

/-- `μ = [ε] - 1` is a unit of `B_cris = B⁺_cris[1/t]`. -/
theorem isUnit_algebraMap_mu : IsUnit (algebraMap W (BCrisAwayPeriod p ε) (mu p ε)) := by
  rw [IsScalarTower.algebraMap_apply W (Localization.Away (p : Dhat))]
  exact isUnit_of_dvd_unit (map_dvd _ (algebraMap_mu_dvd_bCrisPlusPeriod p ε))
    (IsLocalization.Away.algebraMap_isUnit _)

/-- The map `A_inf[1/μ] → B_cris` of `W(S)`-algebras, extending `A_inf → B_cris`. -/
noncomputable def ofAwayMu : Localization.Away (mu p ε) →ₐ[W] BCrisAwayPeriod p ε :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (mu p ε)) (f := Algebra.ofId W _) <| by
    rintro ⟨_, n, rfl⟩
    simpa only [Algebra.ofId_apply, map_pow] using (isUnit_algebraMap_mu p ε).pow n

/-- `A_inf[1/μ] → B_cris` is the only map of `W(S)`-algebras. -/
theorem eq_ofAwayMu (f : Localization.Away (mu p ε) →ₐ[W] BCrisAwayPeriod p ε) :
    f = ofAwayMu p ε :=
  IsLocalization.algHom_ext (Submonoid.powers (mu p ε)) (Algebra.ext_id _ _ _)

end BCrisAwayPeriod

end TauCeti.Perfectoid
