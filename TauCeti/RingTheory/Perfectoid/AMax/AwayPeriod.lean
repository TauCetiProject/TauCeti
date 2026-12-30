/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
public import TauCeti.RingTheory.Perfectoid.AMax.Invariants
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The localization `B⁺_max[1/t]` and its Frobenius

Let `S` be a perfect ring of characteristic `p` and `ε : S`. Write `D̂` for the `p`-adically
completed divided-power envelope of `(ξ)` in `W(S)` (`periodPDEnvelopeCompletion`), and
`B⁺_cris` for `D̂[1/p]`. The period `t = log[ε]` attached to the supplied `ε` is the image
`bCrisPlusPeriod p ε` of `cyclotomicLogarithm p ε` in `B⁺_cris`; its image under `toBMaxPlus` is
the period of `B⁺_max = BMaxPlus p ε`. This file defines the principal localization
`B⁺_max[1/t]` of `B⁺_max` at that image. For `S` the tilt of `𝓞_{ℂ_p}` and
`ε = (1, ζ_p, ζ_{p²}, …)` a compatible system of primitive `p`-power roots of unity, it is
Colmez's period ring `B_max`. For other data it is just the localization (for `ε = 1`, `t = 0`
and the ring is zero).

Since `φ(t) = p t` and `p` is a unit of `B⁺_cris`, the Frobenius image of `t` is a unit of
`B⁺_cris[1/t]` (`isUnit_algebraMap_frobenius_bCrisPlusPeriod`), so the generic
`bMaxAwayFrobenius` extends Frobenius to `B⁺_max[1/t]` for every `ε`. The comparison map
`B⁺_cris[1/t] → B⁺_max[1/t]` and the isomorphism of Frobenius-fixed subrings are the generic
`Localization.awayMap (toBMaxPlus p ε)`, `bMaxAwayFrobenius_awayMap_toBMaxPlus` and
`bMaxAwayFrobeniusEqLocusEquiv` at this `t`.

Over the tilt of a `p`-adically complete domain `A` in which `p` is not a unit, if `ξ` generates
the kernel of Fontaine's map and `ε ^ (1 / p)` does not untilt to `1`, then `t` is a
nonzerodivisor of `B⁺_max`, so `B⁺_max → B⁺_max[1/t]` is injective.

## Main definitions

* `TauCeti.Perfectoid.BMaxAwayPeriod`: the principal localization `B⁺_max[1/t]`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius`: the Frobenius endomorphism of `B⁺_max[1/t]`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.periodUnit`: the period `t` as a unit of `B⁺_max[1/t]`.

## Main results

* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_period`: `φ(t) = p t` in `B⁺_max[1/t]`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_algebraMap_wittVector`: `φ` restricts to the Witt
  vector Frobenius on `W(S)`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.algebraMap_injective`: `B⁺_max → B⁺_max[1/t]` is injective
  over the tilt of a `p`-adically complete domain in which `p` is not a unit, when `ξ` generates
  the kernel of Fontaine's map and `ε ^ (1 / p)` does not untilt to `1`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.nontrivial`: under the same hypotheses, `B⁺_max[1/t]` is not
  the zero ring.

## Implementation notes

The ring depends on the supplied `ε`, like `AMax p ε` and `BMaxPlus p ε`: it is the localization
at the period attached to `ε`. When `ε` comes from a basis of the Tate module, this is the
localization at the line of periods spanned by `t`. Galois actions are not treated here.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.3–4.1.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.Invariants` and
`TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)]

/-- The principal localization `B⁺_max[1/t]` of `B⁺_max` at the period `t = log[ε]` attached to
`ε`. For `S` the tilt of `𝓞_{ℂ_p}` and `ε` a compatible system of primitive `p`-power roots of
unity, this is Colmez's period ring `B_max`. -/
noncomputable abbrev BMaxAwayPeriod (ε : S) :=
  Localization.Away (toBMaxPlus p ε (bCrisPlusPeriod p ε))

namespace BMaxAwayPeriod

/-- The Frobenius endomorphism of `B⁺_max[1/t]`: the generic `bMaxAwayFrobenius` at the period
`t`, which extends `BMaxPlus.frobenius`. -/
noncomputable abbrev frobenius (ε : S) : BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε :=
  bMaxAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)

/-- Frobenius multiplies the period `t` of `B⁺_max[1/t]` by `p`. -/
theorem frobenius_period (ε : S) :
    frobenius p ε (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε))) =
      p * algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)) := by
  simp

/-- The period `t = log[ε]` as a unit of `B⁺_max[1/t]`. -/
noncomputable def periodUnit (ε : S) : (BMaxAwayPeriod p ε)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := BMaxAwayPeriod p ε)
    (toBMaxPlus p ε (bCrisPlusPeriod p ε))).unit

@[simp]
theorem coe_periodUnit (ε : S) : (periodUnit p ε : BMaxAwayPeriod p ε) =
    algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (toBMaxPlus p ε (bCrisPlusPeriod p ε)) :=
  IsUnit.unit_spec _

/-- Frobenius on `B⁺_max[1/t]` restricts to the Witt vector Frobenius on `W(S)`. -/
@[simp]
theorem frobenius_algebraMap_wittVector (ε : S) (a : WittVector p S) :
    frobenius p ε (algebraMap (WittVector p S) (BMaxAwayPeriod p ε) a) =
      algebraMap (WittVector p S) (BMaxAwayPeriod p ε) (WittVector.frobenius a) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p S) (BMaxPlus p ε) (BMaxAwayPeriod p ε),
    frobenius, bMaxAwayFrobenius_algebraMap, BMaxPlus.frobenius_algebraMap_wittVector,
    WittVector.frobeniusEquiv_apply, ← IsScalarTower.algebraMap_apply]

/-- The iterates of Frobenius on `B⁺_max[1/t]` restrict to those of the Witt vector Frobenius on
`W(S)`. -/
@[simp]
theorem iterate_frobenius_algebraMap_wittVector (ε : S) (k : ℕ) (a : WittVector p S) :
    (frobenius p ε)^[k] (algebraMap (WittVector p S) (BMaxAwayPeriod p ε) a) =
      algebraMap (WittVector p S) (BMaxAwayPeriod p ε) (WittVector.frobenius^[k] a) :=
  (Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap_wittVector p ε x).symm) k
    a).symm

/-- Frobenius on `B⁺_max[1/t]` fixes the images of the p-adic integers. -/
@[simp]
theorem frobenius_algebraMap_padicInt (ε : S) (c : ℤ_[p]) :
    frobenius p ε (algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c) =
      algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c := by
  have h : (WittVector.frobenius (p := p) (R := S)).comp (algebraMap ℤ_[p] (WittVector p S)) =
      algebraMap ℤ_[p] (WittVector p S) := PadicInt.ringHom_eq_of_isHausdorff _ _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p S) (BMaxAwayPeriod p ε),
    frobenius_algebraMap_wittVector]
  have hc := RingHom.congr_fun h c
  rw [RingHom.comp_apply] at hc
  rw [hc]

/-- Frobenius on `B⁺_max[1/t]` as an endomorphism over the p-adic integers. -/
noncomputable def frobeniusAlgHom (ε : S) : BMaxAwayPeriod p ε →ₐ[ℤ_[p]] BMaxAwayPeriod p ε where
  toRingHom := frobenius p ε
  commutes' := frobenius_algebraMap_padicInt p ε

/-- Evaluate the scalar-linear Frobenius by applying the underlying ring homomorphism. -/
@[simp]
theorem frobeniusAlgHom_apply (ε : S) (x : BMaxAwayPeriod p ε) :
    frobeniusAlgHom p ε x = frobenius p ε x :=
  (rfl)

end BMaxAwayPeriod

section Tilt

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))]

/-- Let `A` be a `p`-adically complete domain in which `p` is not a unit. The map
`B⁺_max → B⁺_max[1/t]` is injective when `ξ` generates the kernel of Fontaine's map and
`ε ^ (1 / p)` does not untilt to `1`. Regularity of `ξ` modulo `p` follows from these hypotheses
(`isSMulRegular_xi`), since the tilt of a domain is a domain. -/
theorem BMaxAwayPeriod.algebraMap_injective [IsDomain A] (ε : PreTilt A p)
    (hker : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {xi p ε})
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    Function.Injective (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)) := by
  have hξ := ε.isSMulRegular_xi_of_untilt_ne_one hε
  have h : toBMaxPlus p ε (bCrisPlusPeriod p ε) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [bCrisPlusPeriod_def]
    exact toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors p ε hξ hker hε
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr h)

/-- Under the hypotheses of `BMaxAwayPeriod.algebraMap_injective`, `B⁺_max[1/t]` is not the zero
ring: it contains `B⁺_max`, in which `t ≠ 0`. -/
theorem BMaxAwayPeriod.nontrivial [IsDomain A] (ε : PreTilt A p)
    (hker : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {xi p ε})
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    Nontrivial (BMaxAwayPeriod p ε) := by
  have := nontrivial_of_ne _ _ (toBMaxPlus_cyclotomicLogarithm_ne_zero p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one hε) (PreTilt.fontaineTheta_xi_eq_zero_of_ker hker) hε)
  exact (algebraMap_injective p ε hker hε).nontrivial

end Tilt

end TauCeti.Perfectoid
