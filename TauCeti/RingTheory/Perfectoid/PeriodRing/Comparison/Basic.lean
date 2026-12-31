/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Comparison.Basic
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCris.Plus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Comparison of the crystalline and maximal plus period rings

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The comparison maps
`toAMax : A_cris → A_max` and `toBMaxPlus : B⁺_cris → B⁺_max` are induced by the inclusion
`x ^ n / n! = (p ^ n / n!) (x / p) ^ n` for `x ∈ ker θ`. This file shows that they are compatible
with functoriality in `R`, with Fontaine's map `θ`, with Frobenius and with the action of a monoid
acting on `R`.

The Frobenius of `A_max` factors through `toAMax`: since `φ(x)` is divisible by `p` in `A_cris` for
`x ∈ ker θ`, the Witt vector Frobenius extends to a map `frobeniusToACris : A_max → A_cris`, and
both composites with `toAMax` are the Frobenius endomorphisms. The same holds after inverting `p`.
Injectivity of `toAMax` and `toBMaxPlus` is not discussed here.

No generator of `ker θ` occurs. The description of these maps through a generator is in
`TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Comparison.Presentation`.

## Main definitions

* `frobeniusToACris p R : A_max → A_cris`, `frobeniusToBCrisPlus p R : B⁺_max → B⁺_cris`: the
  factorizations of the Frobenius endomorphisms.

## Main results

* `toAMax_algebraMap_periodPDEnvelopeOfIdeal`: the comparison map on the divided-power envelope.
* `toAMax_dpow`: the comparison map sends `x ^ n / n!` to `(p ^ n / n!) (x / p) ^ n`.
* `toAMax_frobeniusToACris`, `frobeniusToACris_toAMax`, `toBMaxPlus_frobeniusToBCrisPlus`,
  `frobeniusToBCrisPlus_toBMaxPlus`: the composites are the Frobenius endomorphisms.
* `range_frobenius_subset_range_toAMax`, `range_frobenius_subset_range_toBMaxPlus`: the inclusions
  `φ(A_max) ⊆ ι(A_cris)` and `φ(B⁺_max) ⊆ ι(B⁺_cris)`.
* `AMax.instNontrivial`, `BMaxPlus.instNontrivial`: the rings `A_max` and `B⁺_max` are not zero.
* `theta_toAMax`, `theta_toBMaxPlus`: compatibility with `θ`.
* `toAMax_map`, `toBMaxPlus_map`, `frobeniusToACris_map`, `frobeniusToBCrisPlus_map`: naturality.
* `toAMax_smul`, `toBMaxPlus_smul`, `frobeniusToACris_smul`, `frobeniusToBCrisPlus_smul`:
  equivariance.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

open periodMaxEnvelopeOfIdeal.Completion (divP frobeniusLiftToPD)

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

section ToMax

/-- On the divided-power envelope of `ker θ`, the comparison map `A_cris → A_max` is the inclusion
in the maximal period envelope. -/
@[simp]
theorem toAMax_algebraMap_periodPDEnvelopeOfIdeal
    (d : periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p))) :
    toAMax p R (algebraMap _ (ACris p R) d) =
      algebraMap (periodMaxEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p))) (AMax p R)
        (periodPDEnvelopeOfIdeal.toMax p _ d) := by
  rw [toAMax_def]
  exact periodPDEnvelopeOfIdeal.completionToMax_algebraMap ..

/-- The comparison map `A_cris → A_max` sends the divided power `x ^ n / n!` of `x ∈ ker θ` to
`(p ^ n / n!) (x / p) ^ n`. -/
theorem toAMax_dpow (x : RingHom.ker (fontaineTheta R p)) (n : ℕ) :
    toAMax p R ((periodPDEnvelopeOfIdeal.Completion.dividedPowers p
        (RingHom.ker (fontaineTheta R p))).dpow n
          (algebraMap (WittVector p (PreTilt R p)) (ACris p R) x)) =
      algebraMap ℤ_[p] (AMax p R) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        divP p (RingHom.ker (fontaineTheta R p)) x ^ n := by
  rw [toAMax_def]
  exact periodPDEnvelopeOfIdeal.completionToMax_dpow p _ x n

/-- The comparison map `A_cris → A_max` is the only ring homomorphism which is the identity on
`A_inf`. -/
theorem eq_toAMax {g : ACris p R →+* AMax p R}
    (hg : ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (ACris p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) : g = toAMax p R := by
  rw [toAMax_def]
  exact periodPDEnvelopeOfIdeal.eq_completionToMax p hg

/-- The comparison map `B⁺_cris → B⁺_max` is the identity on `A_inf`. -/
@[simp]
theorem toBMaxPlus_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    toBMaxPlus p R (algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p R), toBMaxPlus_algebraMap, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]

/-- The comparison map `B⁺_cris → B⁺_max` fixes `1 / p`. -/
@[simp]
theorem toBMaxPlus_invSelf :
    toBMaxPlus p R (IsLocalization.Away.invSelf (S := BCrisPlus p R) (p : ACris p R)) =
      IsLocalization.Away.invSelf (p : AMax p R) := by
  simp [toBMaxPlus_def]

/-- The comparison map `A_cris → A_max` is natural in the ring. -/
theorem toAMax_map (f : R →+* S) (x : ACris p R) :
    toAMax p S (ACris.map p f x) = AMax.map p f (toAMax p R x) := by
  rw [toAMax_def, toAMax_def, ← RingHom.coe_coe (ACris.map p f), ← RingHom.coe_coe (AMax.map p f),
    ACris.map_def, AMax.map_def]
  rw [← periodPDEnvelopeOfIdeal.Completion.mapOfMem_eq_map]
  exact periodPDEnvelopeOfIdeal.completionToMax_mapOfMem p _ _ x

/-- The comparison map `B⁺_cris → B⁺_max` is natural in the ring. -/
theorem toBMaxPlus_map (f : R →+* S) (x : BCrisPlus p R) :
    toBMaxPlus p S (BCrisPlus.map p f x) = BMaxPlus.map p f (toBMaxPlus p R x) := by
  simp only [toBMaxPlus_def, BCrisPlus.map_def, BMaxPlus.map_def, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p (RingHom.ext (toAMax_map p f)) x

/-- The comparison map `A_cris → A_max` commutes with the maps `θ` to `R`. -/
@[simp]
theorem theta_toAMax (hp : IsSMulRegular R (p : R)) (x : ACris p R) :
    AMax.theta p hp (toAMax p R x) = ACris.theta p hp x :=
  RingHom.congr_fun (ACris.eq_theta p hp
    (g := (AMax.theta p hp).comp (toAMax p R : _ →+* AMax p R)) fun w ↦ by simp) x

/-- The comparison map `B⁺_cris → B⁺_max` commutes with the maps `θ` to `R[1/p]`. -/
@[simp]
theorem theta_toBMaxPlus (hp : IsSMulRegular R (p : R)) (x : BCrisPlus p R) :
    BMaxPlus.theta p hp (toBMaxPlus p R x) = BCrisPlus.theta p hp x := by
  simp only [toBMaxPlus_def, BCrisPlus.theta_def, BMaxPlus.theta_def,
    Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp p (RingHom.ext (theta_toAMax p hp)) x

end ToMax

section FrobeniusToCris

variable (R) in
/-- The factorization `A_max → A_cris` of the Frobenius of `A_max`: the extension of the Witt vector
Frobenius to `A_max` with values in `A_cris`. -/
def frobeniusToACris : AMax p R →ₐ[ℤ_[p]] ACris p R where
  __ := frobeniusLiftToPD p (RingHom.ker (fontaineTheta R p)) WittVector.frobenius
    (WittVector.isFrobeniusLift_frobenius p _)
  commutes' := RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    (RingHom.comp _ (algebraMap ℤ_[p] (AMax p R))) (algebraMap ℤ_[p] (ACris p R)))

/-- `frobeniusToACris` is the extension of the Witt vector Frobenius to the completed envelopes. -/
theorem frobeniusToACris_def :
    (frobeniusToACris p R : AMax p R →+* ACris p R) =
      frobeniusLiftToPD p (RingHom.ker (fontaineTheta R p)) WittVector.frobenius
        (WittVector.isFrobeniusLift_frobenius p _) :=
  (rfl)

@[simp]
theorem frobeniusToACris_algebraMap (w : WittVector p (PreTilt R p)) :
    frobeniusToACris p R (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (ACris p R) (WittVector.frobenius w) :=
  periodMaxEnvelopeOfIdeal.Completion.frobeniusLiftToPD_algebraMap ..

/-- The ring `A_max(R)` is not zero, because it maps to `A_cris(R)`, which is not zero. -/
instance AMax.instNontrivial : Nontrivial (AMax p R) :=
  (frobeniusToACris p R : AMax p R →+* ACris p R).domain_nontrivial

/-- The ring `B⁺_max(R)` is not zero, because `A_max(R)` is not zero. -/
instance BMaxPlus.instNontrivial : Nontrivial (BMaxPlus p R) :=
  (BMaxPlus.algebraMap_injective p R).nontrivial

/-- `frobeniusToACris` is the only ring homomorphism `A_max → A_cris` which extends the Witt vector
Frobenius. -/
theorem eq_frobeniusToACris {g : AMax p R →+* ACris p R}
    (hg : ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (ACris p R) (WittVector.frobenius w)) :
    g = frobeniusToACris p R :=
  (periodMaxEnvelopeOfIdeal.Completion.eq_frobeniusLiftToPD p _ _ _ hg).trans
    (frobeniusToACris_def p).symm

/-- The composite `A_max → A_cris → A_max` is the Frobenius of `A_max`. -/
@[simp]
theorem toAMax_frobeniusToACris (y : AMax p R) :
    toAMax p R (frobeniusToACris p R y) = AMax.frobenius p R y := by
  rw [toAMax_def, ← RingHom.coe_coe (frobeniusToACris p R), frobeniusToACris_def,
    ← RingHom.coe_coe (AMax.frobenius p R), AMax.frobenius_def]
  exact periodPDEnvelopeOfIdeal.completionToMax_frobeniusLiftToPD ..

/-- The composite `A_cris → A_max → A_cris` is the Frobenius of `A_cris`. -/
@[simp]
theorem frobeniusToACris_toAMax (x : ACris p R) :
    frobeniusToACris p R (toAMax p R x) = ACris.frobenius p R x := by
  rw [toAMax_def, ← RingHom.coe_coe (frobeniusToACris p R), frobeniusToACris_def,
    ← RingHom.coe_coe (ACris.frobenius p R), ACris.frobenius_def]
  exact periodMaxEnvelopeOfIdeal.Completion.frobeniusLiftToPD_completionToMax ..

/-- The comparison map `A_cris → A_max` commutes with the Frobenius endomorphisms. -/
theorem frobenius_toAMax (x : ACris p R) :
    AMax.frobenius p R (toAMax p R x) = toAMax p R (ACris.frobenius p R x) := by
  rw [← frobeniusToACris_toAMax, toAMax_frobeniusToACris]

variable (R) in
/-- The Frobenius of `A_max` has image in the image of `A_cris`. -/
theorem range_frobenius_subset_range_toAMax :
    Set.range (AMax.frobenius p R) ⊆ Set.range (toAMax p R) :=
  Set.range_subset_iff.mpr fun y ↦ ⟨frobeniusToACris p R y, toAMax_frobeniusToACris p y⟩

/-- `frobeniusToACris` is natural in the ring. -/
theorem frobeniusToACris_map (f : R →+* S) (y : AMax p R) :
    frobeniusToACris p S (AMax.map p f y) = ACris.map p f (frobeniusToACris p R y) := by
  rw [← RingHom.coe_coe (ACris.map p f), ← RingHom.coe_coe (AMax.map p f), ACris.map_def,
    AMax.map_def]
  rw [← periodPDEnvelopeOfIdeal.Completion.mapOfMem_eq_map]
  exact periodMaxEnvelopeOfIdeal.Completion.frobeniusLiftToPD_map p WittVector.frobenius
    (WittVector.isFrobeniusLift_frobenius p _) WittVector.frobenius
    (WittVector.isFrobeniusLift_frobenius p _) _ _
    (RingHom.ext fun w ↦ (WittVector.map_frobenius (PreTilt.map p f) w).symm) y

variable (R) in
/-- The factorization `B⁺_max → B⁺_cris` of the Frobenius of `B⁺_max`, obtained from
`frobeniusToACris` by inverting `p`. -/
def frobeniusToBCrisPlus : BMaxPlus p R →ₐ[ℚ_[p]] BCrisPlus p R :=
  Localization.awayNatCastMapₐ ℚ_[p] p (frobeniusToACris p R)

/-- `frobeniusToBCrisPlus` is the localization of `frobeniusToACris` at `p`. -/
theorem frobeniusToBCrisPlus_def :
    frobeniusToBCrisPlus p R = Localization.awayNatCastMapₐ ℚ_[p] p (frobeniusToACris p R) :=
  (rfl)

@[simp]
theorem frobeniusToBCrisPlus_algebraMap (y : AMax p R) :
    frobeniusToBCrisPlus p R (algebraMap (AMax p R) (BMaxPlus p R) y) =
      algebraMap (ACris p R) (BCrisPlus p R) (frobeniusToACris p R y) := by
  simp [frobeniusToBCrisPlus]

/-- `frobeniusToBCrisPlus` extends the Witt vector Frobenius. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobeniusToBCrisPlus p R (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax p R), frobeniusToBCrisPlus_algebraMap,
    frobeniusToACris_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- `frobeniusToBCrisPlus` fixes `1 / p`. -/
@[simp]
theorem frobeniusToBCrisPlus_invSelf :
    frobeniusToBCrisPlus p R (IsLocalization.Away.invSelf (S := BMaxPlus p R) (p : AMax p R)) =
      IsLocalization.Away.invSelf (p : ACris p R) := by
  simp [frobeniusToBCrisPlus]

/-- The composite `B⁺_max → B⁺_cris → B⁺_max` is the Frobenius of `B⁺_max`. -/
@[simp]
theorem toBMaxPlus_frobeniusToBCrisPlus (y : BMaxPlus p R) :
    toBMaxPlus p R (frobeniusToBCrisPlus p R y) = BMaxPlus.frobenius p R y := by
  simp only [toBMaxPlus_def, frobeniusToBCrisPlus_def, BMaxPlus.frobenius_def,
    Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp p (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      AlgHom.restrictScalars_apply, toAMax_frobeniusToACris]) y

/-- The composite `B⁺_cris → B⁺_max → B⁺_cris` is the Frobenius of `B⁺_cris`. -/
@[simp]
theorem frobeniusToBCrisPlus_toBMaxPlus (x : BCrisPlus p R) :
    frobeniusToBCrisPlus p R (toBMaxPlus p R x) = BCrisPlus.frobenius p R x := by
  simp only [toBMaxPlus_def, frobeniusToBCrisPlus_def, BCrisPlus.frobenius_def,
    Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp p (RingHom.ext fun y ↦ by
    rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      AlgHom.restrictScalars_apply, frobeniusToACris_toAMax]) x

/-- The comparison map `B⁺_cris → B⁺_max` commutes with the Frobenius endomorphisms. -/
theorem frobenius_toBMaxPlus (x : BCrisPlus p R) :
    BMaxPlus.frobenius p R (toBMaxPlus p R x) = toBMaxPlus p R (BCrisPlus.frobenius p R x) := by
  rw [← frobeniusToBCrisPlus_toBMaxPlus, toBMaxPlus_frobeniusToBCrisPlus]

variable (R) in
/-- The Frobenius of `B⁺_max` has image in the image of `B⁺_cris`. -/
theorem range_frobenius_subset_range_toBMaxPlus :
    Set.range (BMaxPlus.frobenius p R) ⊆ Set.range (toBMaxPlus p R) :=
  Set.range_subset_iff.mpr fun y ↦ ⟨frobeniusToBCrisPlus p R y, toBMaxPlus_frobeniusToBCrisPlus p y⟩

/-- `frobeniusToBCrisPlus` is natural in the ring. -/
theorem frobeniusToBCrisPlus_map (f : R →+* S) (y : BMaxPlus p R) :
    frobeniusToBCrisPlus p S (BMaxPlus.map p f y) =
      BCrisPlus.map p f (frobeniusToBCrisPlus p R y) := by
  simp only [frobeniusToBCrisPlus_def, BCrisPlus.map_def, BMaxPlus.map_def,
    Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p (RingHom.ext (frobeniusToACris_map p f)) y

end FrobeniusToCris

section Action

variable {p} {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G)

/-- The comparison map `A_cris → A_max` is equivariant. -/
theorem toAMax_smul (x : ACris p R) : toAMax p R (g • x) = g • toAMax p R x :=
  toAMax_map p _ x

/-- The comparison map `B⁺_cris → B⁺_max` is equivariant. -/
theorem toBMaxPlus_smul (x : BCrisPlus p R) : toBMaxPlus p R (g • x) = g • toBMaxPlus p R x :=
  toBMaxPlus_map p _ x

/-- The Frobenius factorization `A_max → A_cris` is equivariant. -/
theorem frobeniusToACris_smul (y : AMax p R) :
    frobeniusToACris p R (g • y) = g • frobeniusToACris p R y :=
  frobeniusToACris_map p _ y

/-- The Frobenius factorization `B⁺_max → B⁺_cris` is equivariant. -/
theorem frobeniusToBCrisPlus_smul (y : BMaxPlus p R) :
    frobeniusToBCrisPlus p R (g • y) = g • frobeniusToBCrisPlus p R y :=
  frobeniusToBCrisPlus_map p _ y

end Action

end TauCeti.Perfectoid
