/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Action.EndomorphismInvariants
public import TauCeti.Algebra.Ring.EqLocus
public import TauCeti.RingTheory.Perfectoid.AMax.ACris

/-!
# Frobenius and Galois invariants of `A_max`, `B⁺_max`, and their localizations

For a perfect ring `S` of characteristic `p` and `ε : S`,
`TauCeti.RingTheory.Perfectoid.AMax.ACris` constructs the comparison maps
`toAMax : A_cris →ₐ[W(S)] A_max` and `toBMaxPlus : B_cris⁺ →+* B⁺_max` together with the Frobenius
factorizations `frobeniusToACris : A_max →+* A_cris` and
`frobeniusToBCrisPlus : B⁺_max →+* B_cris⁺`.

Because `ι ∘ ψ = φ_max` and `ψ ∘ ι = φ_cris`, `RingHom.eqLocusEquivOfFactor` identifies the
Frobenius-fixed subrings `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`
with no injectivity assumption on `toAMax` or `toBMaxPlus`. Moreover, for any element
`t : B_cris⁺` whose Frobenius image is a unit in `B_cris⁺[1/t]` (such as `t = log[ε]`, where
`φ(t) = p · t` and `p` is already a unit in `B_cris⁺`), the comparison map and Frobenius
factorization extend uniquely to `B_cris = B_cris⁺[1/t]` and `B_max = B⁺_max[1/ι(t)]`, yielding
`B_cris^{φ=1} ≃+* B_max^{φ=1}` and `B_max^{φ=1} = ι(B_cris^{φ=1})`.

When a monoid `G` acts by ring endomorphisms on `B_cris⁺[1/t]` and `B⁺_max[1/ι(t)]` compatibly with
`toBMaxAway` and `bMaxAwayFrobenius`, combining the Frobenius-image inclusion
`φ(B_max) ⊆ ι(B_cris)` with `RingHom.map_fixedPoints_subring_eq_of_range_subset` identifies
`B_max^G = ι(B_cris^G)` (and `FixedPoints.subring B_cris G ≃+* FixedPoints.subring B_max G`)
whenever `φ` is injective on `B_max` and surjective on `B_cris^G`.

## Main definitions and results

* `TauCeti.Perfectoid.aMaxFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_aCrisFrobeniusEqLocus_toAMax`:
  `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `ι(A_cris^{φ=1}) = A_max^{φ=1}`.
* `TauCeti.Perfectoid.bMaxPlusFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`:
  `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}` and `ι((B_cris⁺)^{φ=1}) = (B⁺_max)^{φ=1}`.
* `TauCeti.Perfectoid.toBMaxAway`, `TauCeti.Perfectoid.frobeniusToBCrisAway`,
  `TauCeti.Perfectoid.bCrisAwayFrobenius`, `TauCeti.Perfectoid.bMaxAwayFrobenius`,
  `TauCeti.Perfectoid.toBMaxAway_comp_frobeniusToBCrisAway`,
  `TauCeti.Perfectoid.frobeniusToBCrisAway_comp_toBMaxAway`:
  localized comparison and Frobenius factorization on `B_cris⁺[1/t]` and `B⁺_max[1/ι(t)]`.
* `TauCeti.Perfectoid.bMaxAwayFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_bCrisAwayFrobeniusEqLocus_toBMaxAway`:
  `B_cris^{φ=1} ≃+* B_max^{φ=1}` and `ι(B_cris^{φ=1}) = B_max^{φ=1}`.
* `TauCeti.Perfectoid.map_fixedPoints_subring_toBMaxAway`,
  `TauCeti.Perfectoid.fixedPointsSubringEquivToBMaxAway`:
  `B_max^G = ι(B_cris^G)` and `B_cris^G ≃+* B_max^G` under equivariant `G`-actions.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.ACris`,
`TauCeti.Algebra.Ring.EqLocus`, and `TauCeti.Algebra.Ring.Action.EndomorphismInvariants`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)
local notation "BCrisPlus" => Localization.Away (p : Dhat)
local notation "φACris" => periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)
local notation "φBCrisPlus" => Localization.awayNatCastMap p φACris

/-- `toAMax` and `frobeniusToACris` restrict to inverse ring isomorphisms
`A_cris^{φ=1} ≃+* A_max^{φ=1}`. -/
noncomputable def aMaxFrobeniusEqLocusEquiv :
    (φACris).eqLocus (RingHom.id Dhat) ≃+* (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.eqLocusEquivOfFactor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- `A_max^{φ=1} = toAMax(A_cris^{φ=1})`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    ((φACris).eqLocus (RingHom.id Dhat)).map (toAMax p ε).toRingHom =
      (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.map_eqLocus_eq_of_factor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- `toBMaxPlus` and `frobeniusToBCrisPlus` restrict to inverse ring isomorphisms
`(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`. -/
noncomputable def bMaxPlusFrobeniusEqLocusEquiv :
    (φBCrisPlus).eqLocus (RingHom.id BCrisPlus) ≃+*
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).eqLocusEquivOfFactor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

/-- `(B⁺_max)^{φ=1} = toBMaxPlus((B_cris⁺)^{φ=1})`. -/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    ((φBCrisPlus).eqLocus (RingHom.id BCrisPlus)).map (toBMaxPlus p ε) =
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).map_eqLocus_eq_of_factor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

section Away

/-- Localized comparison map `B_cris⁺[1/t] →+* B⁺_max[1/ι(t)]`. -/
noncomputable def toBMaxAway (t : Localization.Away (p : Dhat)) :
    Localization.Away t →+* Localization.Away (toBMaxPlus p ε t) :=
  IsLocalization.Away.lift t
    (g := (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))).comp (toBMaxPlus p ε))
    (IsLocalization.Away.algebraMap_isUnit (toBMaxPlus p ε t))

/-- Localized Frobenius factorization `B⁺_max[1/ι(t)] →+* B_cris⁺[1/t]` when `φ(t)` is a unit in
`B_cris⁺[1/t]` (e.g. `t = log[ε]` with `φ(t) = p · t`). -/
noncomputable def frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp (frobeniusToBCrisPlus p ε))
    (by simpa only [RingHom.comp_apply, frobeniusToBCrisPlus_toBMaxPlus] using ht)

/-- Localized Frobenius endomorphism on `B_cris⁺[1/t]`. -/
noncomputable def bCrisAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp φBCrisPlus) ht

/-- Localized Frobenius endomorphism on `B⁺_max[1/ι(t)]`. -/
noncomputable def bMaxAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away (toBMaxPlus p ε t) :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))).comp
      (BMaxPlus.frobenius p ε))
    (by
      have hmap := ht.map (toBMaxAway p ε t)
      have hcomm : toBMaxAway p ε t (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)) =
          algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
            (BMaxPlus.frobenius p ε (toBMaxPlus p ε t)) := by
        simp [toBMaxAway, frobenius_toBMaxPlus]
      simpa only [RingHom.comp_apply, hcomm] using hmap)

/-- `toBMaxAway ∘ frobeniusToBCrisAway = bMaxAwayFrobenius`. -/
theorem toBMaxAway_comp_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (toBMaxAway p ε t).comp (frobeniusToBCrisAway p ε t ht) = bMaxAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε t))
  ext x
  simp [toBMaxAway, frobeniusToBCrisAway, bMaxAwayFrobenius]

/-- `frobeniusToBCrisAway ∘ toBMaxAway = bCrisAwayFrobenius`. -/
theorem frobeniusToBCrisAway_comp_toBMaxAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (frobeniusToBCrisAway p ε t ht).comp (toBMaxAway p ε t) = bCrisAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext x
  simp [toBMaxAway, frobeniusToBCrisAway, bCrisAwayFrobenius]

/-- `toBMaxAway` and `frobeniusToBCrisAway` restrict to inverse ring isomorphisms
`B_cris^{φ=1} ≃+* B_max^{φ=1}` for `B_cris = B_cris⁺[1/t]` and `B_max = B⁺_max[1/ι(t)]`. -/
noncomputable def bMaxAwayFrobeniusEqLocusEquiv (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t)) ≃+*
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (toBMaxAway p ε t).eqLocusEquivOfFactor (frobeniusToBCrisAway p ε t ht)
    (toBMaxAway_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_toBMaxAway p ε t ht)

/-- `B_max^{φ=1} = ι(B_cris^{φ=1})` for `B_cris = B_cris⁺[1/t]` and `B_max = B⁺_max[1/ι(t)]`. -/
theorem map_bCrisAwayFrobeniusEqLocus_toBMaxAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    ((bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))).map
        (toBMaxAway p ε t) =
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (toBMaxAway p ε t).map_eqLocus_eq_of_factor (frobeniusToBCrisAway p ε t ht)
    (toBMaxAway_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_toBMaxAway p ε t ht)

/-- For a monoid `G` acting equivariantly on `B_cris = B_cris⁺[1/t]` and `B_max = B⁺_max[1/ι(t)]`,
if `toBMaxAway` and `bMaxAwayFrobenius` are injective and `bCrisAwayFrobenius` is surjective on
`B_cris^G`, then `B_max^G = ι(B_cris^G)`. -/
theorem map_fixedPoints_subring_toBMaxAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    {G : Type*} [Monoid G]
    [MulSemiringAction G (Localization.Away t)]
    [MulSemiringAction G (Localization.Away (toBMaxPlus p ε t))]
    (hι : Function.Injective (toBMaxAway p ε t))
    (hι_smul : ∀ (g : G) (r : Localization.Away t),
      toBMaxAway p ε t (g • r) = g • toBMaxAway p ε t r)
    (hφ_inj : Function.Injective (bMaxAwayFrobenius p ε t ht))
    (hφ_smul : ∀ (g : G) (s : Localization.Away (toBMaxPlus p ε t)),
      bMaxAwayFrobenius p ε t ht (g • s) = g • bMaxAwayFrobenius p ε t ht s)
    (hsurj : ∀ r ∈ FixedPoints.subring (Localization.Away t) G,
      ∃ r' ∈ FixedPoints.subring (Localization.Away t) G, bCrisAwayFrobenius p ε t ht r' = r) :
    (FixedPoints.subring (Localization.Away t) G).map (toBMaxAway p ε t) =
      FixedPoints.subring (Localization.Away (toBMaxPlus p ε t)) G := by
  have hcomm : (bMaxAwayFrobenius p ε t ht).comp (toBMaxAway p ε t) =
      (toBMaxAway p ε t).comp (bCrisAwayFrobenius p ε t ht) := by
    rw [← toBMaxAway_comp_frobeniusToBCrisAway p ε t ht, RingHom.comp_assoc,
      frobeniusToBCrisAway_comp_toBMaxAway p ε t ht]
  have hrange : Set.range (bMaxAwayFrobenius p ε t ht) ⊆ Set.range (toBMaxAway p ε t) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨frobeniusToBCrisAway p ε t ht y,
      RingHom.congr_fun (toBMaxAway_comp_frobeniusToBCrisAway p ε t ht) y⟩
  exact (toBMaxAway p ε t).map_fixedPoints_subring_eq_of_range_subset hι hι_smul hcomm
    hφ_inj hφ_smul hrange hsurj

/-- Ring isomorphism `B_cris^G ≃+* B_max^G` under the hypotheses of
`map_fixedPoints_subring_toBMaxAway`. -/
noncomputable def fixedPointsSubringEquivToBMaxAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    {G : Type*} [Monoid G]
    [MulSemiringAction G (Localization.Away t)]
    [MulSemiringAction G (Localization.Away (toBMaxPlus p ε t))]
    (hι : Function.Injective (toBMaxAway p ε t))
    (hι_smul : ∀ (g : G) (r : Localization.Away t),
      toBMaxAway p ε t (g • r) = g • toBMaxAway p ε t r)
    (hφ_inj : Function.Injective (bMaxAwayFrobenius p ε t ht))
    (hφ_smul : ∀ (g : G) (s : Localization.Away (toBMaxPlus p ε t)),
      bMaxAwayFrobenius p ε t ht (g • s) = g • bMaxAwayFrobenius p ε t ht s)
    (hsurj : ∀ r ∈ FixedPoints.subring (Localization.Away t) G,
      ∃ r' ∈ FixedPoints.subring (Localization.Away t) G, bCrisAwayFrobenius p ε t ht r' = r) :
    FixedPoints.subring (Localization.Away t) G ≃+*
      FixedPoints.subring (Localization.Away (toBMaxPlus p ε t)) G :=
  (toBMaxAway p ε t).fixedPointsSubringEquivOfRangeSubset hι hι_smul
    (by
      rw [← toBMaxAway_comp_frobeniusToBCrisAway p ε t ht, RingHom.comp_assoc,
        frobeniusToBCrisAway_comp_toBMaxAway p ε t ht])
    hφ_inj hφ_smul
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨frobeniusToBCrisAway p ε t ht y,
        RingHom.congr_fun (toBMaxAway_comp_frobeniusToBCrisAway p ε t ht) y⟩)
    hsurj

end Away

end TauCeti.Perfectoid
