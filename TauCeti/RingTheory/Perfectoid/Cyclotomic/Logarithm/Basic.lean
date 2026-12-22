/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Logarithm

/-!
# The cyclotomic logarithm in the completed principal envelope

Let `S` be a perfect ring of characteristic `p`. The factorization
`μ = [ε] - 1 = ξ * φ⁻¹(μ)` puts `μ` in the divided-power ideal of the principal envelope of `ξ`.
Its logarithmic series therefore converges in the ordinary `p`-adic completion of that
explicit envelope. This is the expression defining the crystalline period for a compatible
primitive system of roots of unity in the tilt of a perfectoid integer ring.

The construction uses any `ℤ_p`-algebra structure on `W(S)`; the canonical one is supplied by
`TauCeti.WittVector.padicIntHom`. No primitivity assumption is needed for convergence.

Frobenius multiplies the period by `p`: the continuous extension of Witt Frobenius to the
completed envelope sends `t = log[ε]` to `p t`
(`TauCeti.Perfectoid.wittFrobenius_cyclotomicLogarithm`), because `φ([ε]) = [ε]^p` and the
logarithm turns `p`-th powers into multiples by `p`.
Its image `bCrisPlusPeriod p ε` in `B⁺_cris = D̂[1/p]`, where `D̂` is the completed envelope,
therefore satisfies `φ(t) = p t` there, so `φ(t)` becomes a unit once `t` is inverted
(`TauCeti.Perfectoid.isUnit_algebraMap_frobenius_bCrisPlusPeriod`).
Nonvanishing of the period, its Galois identity, and comparison with the de Rham logarithm
are not asserted here.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.3–2.3.4.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open Filter Topology Finset

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (_root_.WittVector p S)] (ε : S)

local notation "W" => _root_.WittVector p S
local notation "D" => periodPDEnvelope p W (xi p ε)
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)
local notation "ι" => algebraMap D Dhat
local notation "τ" => RingEquiv.symm (_root_.WittVector.frobeniusEquiv p S) (mu p ε)

/-- The image of `μ = [ε] - 1` lies in the principal divided-power ideal of the envelope of `ξ`. -/
@[simp]
theorem algebraMap_mu_mem_xiIdeal :
    algebraMap W D (mu p ε) ∈ periodPDEnvelope.xiIdeal p W (xi p ε) := by
  rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  exact Ideal.mul_mem_right _ _ (periodPDEnvelope.algebraMap_mem_xiIdeal p W (xi p ε))

/-- The cyclotomic `μ` as an element of the base-compatible divided-power ideal. -/
def muPD : periodPDEnvelope.pdIdeal p W (xi p ε) :=
  ⟨algebraMap W D (mu p ε), periodPDEnvelope.xiIdeal_le_pdIdeal p W (xi p ε)
    (algebraMap_mu_mem_xiIdeal p ε)⟩

@[simp]
theorem coe_muPD : (muPD p ε : D) = algebraMap W D (mu p ε) :=
  (rfl)

@[simp]
theorem muPD_one : muPD p (1 : S) = 0 := by
  apply Subtype.ext
  simp

/-- The divided powers of `μ` in the envelope of `ξ` are `φ⁻¹(μ)^n` times the explicit divided
powers of `ξ`. -/
@[simp]
theorem dividedPowers_dpow_algebraMap_mu (n : ℕ) :
    (periodPDEnvelope.dividedPowers p W (xi p ε)).dpow n (algebraMap W D (mu p ε)) =
      algebraMap W D τ ^ n * periodPDEnvelope.dp p W (xi p ε) n := by
  have hmu : algebraMap W D (mu p ε) =
      algebraMap W D (xi p ε) * algebraMap W D τ := by
    simpa only [map_mul] using
      congrArg (algebraMap W D) (mu_eq_xi_mul_frobeniusEquiv_symm p ε)
  rw [hmu, DividedPowers.dpow_mul_right (periodPDEnvelope.dividedPowers p W (xi p ε))
      (periodPDEnvelope.xiIdeal_le_pdIdeal p W (xi p ε)
        (periodPDEnvelope.algebraMap_mem_xiIdeal p W (xi p ε))),
    periodPDEnvelope.dividedPowers_dpow_algebraMap, mul_comm]

/-- The convergent cyclotomic logarithm `log[ε]` in the ordinary `p`-adic completion of the
explicit envelope of the cyclotomic `ξ`. -/
def cyclotomicLogarithm : Dhat :=
  periodPDEnvelopeCompletion.logOneAdd p W (xi p ε) (muPD p ε)

/-- The cyclotomic logarithm is the general envelope logarithm evaluated at `μ`. -/
theorem cyclotomicLogarithm_eq_logOneAdd :
    cyclotomicLogarithm p ε = periodPDEnvelopeCompletion.logOneAdd p W (xi p ε) (muPD p ε) :=
  (rfl)

/-- The cyclotomic logarithmic series converges, including at `p = 2`, with each term expressed
using the explicit generators `ξ^n/n!` of the principal envelope. -/
theorem hasSum_cyclotomicLogarithm :
    HasSum (fun n : ℕ ↦ ι ((-1 : D) ^ n * (n.factorial : D) *
      (algebraMap W D τ ^ (n + 1) * periodPDEnvelope.dp p W (xi p ε) (n + 1))))
      (cyclotomicLogarithm p ε) := by
  rw [cyclotomicLogarithm_eq_logOneAdd]
  simpa only [coe_muPD, dividedPowers_dpow_algebraMap_mu] using
    periodPDEnvelopeCompletion.hasSum_logOneAdd p W (xi p ε) (muPD p ε)

/-- The cyclotomic logarithm is the sum of its convergent divided-power expansion. -/
theorem cyclotomicLogarithm_eq_tsum :
    cyclotomicLogarithm p ε = ∑' n : ℕ, ι ((-1 : D) ^ n * (n.factorial : D) *
      (algebraMap W D τ ^ (n + 1) * periodPDEnvelope.dp p W (xi p ε) (n + 1))) :=
  (hasSum_cyclotomicLogarithm p ε).tsum_eq.symm

@[simp]
theorem cyclotomicLogarithm_one : cyclotomicLogarithm p (1 : S) = 0 := by
  rw [cyclotomicLogarithm_eq_logOneAdd, muPD_one, periodPDEnvelopeCompletion.logOneAdd_zero]

/-- Modulo `p^k`, the cyclotomic logarithm is computed by any partial sum containing at least
`p^k` terms of its explicit divided-power expansion. -/
theorem evalₐ_cyclotomicLogarithm {k N : ℕ} (hN : p ^ k ≤ N) :
    AdicCompletion.evalₐ (Ideal.span {(p : D)}) k (cyclotomicLogarithm p ε) =
      Ideal.Quotient.mk _ (∑ n ∈ range N, (-1 : D) ^ n * (n.factorial : D) *
        (algebraMap W D τ ^ (n + 1) * periodPDEnvelope.dp p W (xi p ε) (n + 1))) := by
  rw [cyclotomicLogarithm_eq_logOneAdd]
  simpa only [coe_muPD, dividedPowers_dpow_algebraMap_mu] using
    periodPDEnvelopeCompletion.evalₐ_logOneAdd p W (xi p ε) (muPD p ε) hN

/-- **Frobenius multiplies the cyclotomic logarithm by `p`:** `φ(log[ε]) = p log[ε]` for the
continuous extension `φ` of Witt Frobenius to the completed envelope. No primitivity assumption
on `ε` is needed. -/
@[simp]
theorem wittFrobenius_cyclotomicLogarithm :
    periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) (cyclotomicLogarithm p ε) =
      p * cyclotomicLogarithm p ε := by
  have hF : (periodPDEnvelope.wittFrobenius p S (xi p ε)).mapPeriodPDEnvelopeCompletion =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) :=
    periodPDEnvelopeCompletion.wittFrobenius_unique p S _ _
      (periodPDEnvelope.wittFrobenius p S (xi p ε)).mapPeriodPDEnvelopeCompletion_of
  rw [cyclotomicLogarithm_eq_logOneAdd, ← hF, periodPDEnvelopeCompletion.map_logOneAdd p W
    (xi p ε) _ (periodPDEnvelope.isDPMorphism_wittFrobenius p S (xi p ε)), ← nsmul_eq_mul]
  refine periodPDEnvelopeCompletion.logOneAdd_eq_nsmul p W (xi p ε) ?_
  simp [mu_eq]

/-- The cyclotomic period `t = log[ε]` in `B⁺_cris = D̂[1/p]`: the image of
`cyclotomicLogarithm p ε` in the localization of `D̂` away from `p`. -/
def bCrisPlusPeriod : Localization.Away (p : Dhat) :=
  algebraMap Dhat _ (cyclotomicLogarithm p ε)

/-- Defining equation of `bCrisPlusPeriod`. -/
theorem bCrisPlusPeriod_def :
    bCrisPlusPeriod p ε =
      algebraMap Dhat (Localization.Away (p : Dhat)) (cyclotomicLogarithm p ε) :=
  (rfl)

/-- Frobenius multiplies the period `t` of `B⁺_cris = D̂[1/p]` by `p`. -/
@[simp]
theorem awayNatCastMap_wittFrobenius_bCrisPlusPeriod :
    Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε))
      (bCrisPlusPeriod p ε) = p * bCrisPlusPeriod p ε := by
  simp [bCrisPlusPeriod_def, Localization.awayNatCastMap_algebraMap]

/-- The Frobenius image of `t` becomes a unit in `B⁺_cris[1/t]`, since it is `p t` and `p` is a
unit of `B⁺_cris = D̂[1/p]`. -/
theorem isUnit_algebraMap_frobenius_bCrisPlusPeriod :
    IsUnit (algebraMap (Localization.Away (p : Dhat)) (Localization.Away (bCrisPlusPeriod p ε))
      (Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε))
        (bCrisPlusPeriod p ε))) := by
  have hp : IsUnit (p : Localization.Away (p : Dhat)) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : Dhat)) (p : Dhat)
  rw [awayNatCastMap_wittFrobenius_bCrisPlusPeriod, map_mul]
  refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit _)
  simpa only [map_natCast] using
    hp.map (algebraMap (Localization.Away (p : Dhat)) (Localization.Away (bCrisPlusPeriod p ε)))

end TauCeti.Perfectoid
