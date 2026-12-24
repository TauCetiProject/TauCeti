/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.BaseChange
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.Noetherian.Localization
import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# G-rings

A ring `R` is a *G-ring* if it is Noetherian and, for every prime `p` of `R`, the completion map
`R_p → R̂_p` of the local ring `R_p` at its maximal ideal is a regular ring map (Stacks,
Definition 15.51.1). Since `R̂_p` is flat over the Noetherian ring `R_p`, this says that the
*formal fibres* `κ(q) ⊗[R_p] R̂_p`, for `q` a prime of `R_p`, are geometrically regular. Being a
G-ring is the first half of quasi-excellence; the second is the J-2 condition on regular loci.

## Main definitions and results

* `TauCeti.Excellence.IsGRing R`: `R` is a G-ring.
* `TauCeti.Excellence.isGRing_iff`: a Noetherian ring is a G-ring if and only if all its formal
  fibres are geometrically regular; flatness of the completions is automatic.
* `TauCeti.Excellence.IsGRing.of_ringEquiv`: being a G-ring is invariant under ring isomorphisms.
* `TauCeti.Excellence.IsGRing.of_isLocalization`: a localization of a G-ring is a G-ring.
* `TauCeti.Excellence.IsGRing.quotient`, `TauCeti.Excellence.IsGRing.of_surjective`: a quotient of
  a G-ring is a G-ring.
* `TauCeti.Excellence.isGRing_iff_of_span_eq_top` checks the G-ring property on a principal
  open cover given by `Ideal.span s = ⊤`.
* `TauCeti.Excellence.IsGRing.of_isArtinianRing`: an Artinian ring is a G-ring, as each of its
  local rings is its own completion. This covers fields, the zero ring and the dual numbers.
* `TauCeti.Excellence.IsGRing.of_isAdicComplete`: a complete Noetherian local ring of dimension at
  most one is a G-ring, for instance a complete discrete valuation ring such as `k⟦X⟧` or `ℤ_[p]`.
  The Stacks Project shows that every complete Noetherian local ring is a G-ring; that is not proved
  here.

## References

* The Stacks Project, Section 15.51 (G-rings), Definition 15.51.1.
-/

public section

universe u v

open IsLocalRing PowerSeries

namespace TauCeti.Excellence

/-- A ring `R` is a *G-ring* if it is Noetherian and for every prime `p` of `R` the completion
`R_p → R̂_p` of the local ring at `p` along its maximal ideal is a regular ring map, that is, `R_p`
has geometrically regular formal fibres (Stacks, Definition 15.51.1). -/
class IsGRing (R : Type u) [CommRing R] : Prop where
  /-- A G-ring is Noetherian. -/
  isNoetherianRing : IsNoetherianRing R
  /-- The completion of the local ring of a G-ring at a prime is a regular algebra. -/
  regularAlgebraMap_adicCompletion (p : Ideal R) [p.IsPrime] :
    RegularAlgebraMap (Localization.AtPrime p)
      (AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p))

attribute [instance] IsGRing.isNoetherianRing IsGRing.regularAlgebraMap_adicCompletion

/-- A Noetherian ring is a G-ring if and only if its formal fibres are geometrically regular: for
all primes `p` of `R` and `q` of `R_p`, the fibre `κ(q) ⊗[R_p] R̂_p` of the completion `R̂_p` is a
geometrically regular `κ(q)`-algebra. Flatness of `R̂_p` over `R_p` holds for every Noetherian
ring. -/
theorem isGRing_iff {R : Type u} [CommRing R] :
    IsGRing R ↔ IsNoetherianRing R ∧ ∀ (p : Ideal R) [p.IsPrime]
      (q : Ideal (Localization.AtPrime p)) [q.IsPrime],
      GeometricallyRegular q.ResidueField
        (q.Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p))) :=
  ⟨fun _ ↦ ⟨inferInstance, fun _ _ _ _ ↦ inferInstance⟩,
    fun ⟨_, h⟩ ↦ ⟨inferInstance, fun p _ ↦ ⟨inferInstance, h p⟩⟩⟩

namespace IsGRing

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Being a G-ring is invariant under ring isomorphisms. -/
theorem of_ringEquiv [IsGRing R] (e : R ≃+* S) : IsGRing S where
  isNoetherianRing := isNoetherianRing_of_ringEquiv R e
  regularAlgebraMap_adicCompletion q _ :=
    (Localization.localRingEquiv (q.comap e) q e rfl).regularAlgebraMap_adicCompletion
      (map_ringEquiv_maximalIdeal _)

/-- A localization of a G-ring is a G-ring. -/
theorem of_isLocalization [Algebra R S] [IsGRing R] (M : Submonoid R) [IsLocalization M S] :
    IsGRing S where
  isNoetherianRing := IsLocalization.isNoetherianRing M S inferInstance
  regularAlgebraMap_adicCompletion q _ := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q) q
    exact (IsLocalization.algEquiv (q.comap (algebraMap R S)).primeCompl
        (Localization.AtPrime (q.comap (algebraMap R S))) (Localization.AtPrime q)).toRingEquiv
      |>.regularAlgebraMap_adicCompletion (map_ringEquiv_maximalIdeal _)

/-- The localization `Localization M` of a G-ring is a G-ring. -/
instance localization [IsGRing R] (M : Submonoid R) : IsGRing (Localization M) :=
  of_isLocalization M

/-- A quotient of a G-ring is a G-ring. The local ring of `R ⧸ I` at a prime `q` is `R_p ⧸ I R_p`
for the prime `p` of `R` below `q`, and its completion is the base change of `R_p → R̂_p` along
`R_p → R_p ⧸ I R_p` (`Ideal.regularAlgebraMap_adicCompletion_quotient`). -/
instance quotient [IsGRing R] (I : Ideal R) : IsGRing (R ⧸ I) where
  isNoetherianRing := inferInstance
  regularAlgebraMap_adicCompletion q _ := by
    let p := q.comap (Ideal.Quotient.mk I)
    let J := I.map (algebraMap R (Localization.AtPrime p))
    have hsub : Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl = q.primeCompl := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rintro ⟨y, hy, hyx⟩
      rw [← hyx]
      exact hy
    have : IsLocalization q.primeCompl (Localization.AtPrime p ⧸ J) := hsub ▸ inferInstance
    let e := (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime p ⧸ J)
      (Localization.AtPrime q)).toRingEquiv
    have := (maximalIdeal (Localization.AtPrime p)).regularAlgebraMap_adicCompletion_quotient J
    refine e.regularAlgebraMap_adicCompletion
      (I := (maximalIdeal (Localization.AtPrime p)).map (Ideal.Quotient.mk J)) ?_
    rw [Ideal.map_map]
    exact map_maximalIdeal_of_surjective _ (e.surjective.comp Ideal.Quotient.mk_surjective)

/-- The target of a surjective ring homomorphism from a G-ring is a G-ring. -/
theorem of_surjective [IsGRing R] (f : R →+* S) (hf : Function.Surjective f) : IsGRing S :=
  of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)

/-- An Artinian ring is a G-ring. This covers fields and the zero ring. -/
instance (priority := 100) of_isArtinianRing [IsArtinianRing R] : IsGRing R where
  isNoetherianRing := inferInstance
  regularAlgebraMap_adicCompletion p _ :=
    (maximalIdeal (Localization.AtPrime p)).regularAlgebraMap_adicCompletion_of_isAdicComplete

/-- A Noetherian local ring of dimension at most one that is complete along its maximal ideal is a
G-ring. This covers complete discrete valuation rings such as `k⟦X⟧` and `ℤ_[p]`. -/
theorem of_isAdicComplete [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [IsAdicComplete (maximalIdeal R) R] : IsGRing R where
  isNoetherianRing := inferInstance
  regularAlgebraMap_adicCompletion p _ := by
    -- A prime of `R` is either minimal, with Artinian local ring, or the maximal ideal.
    rcases Ring.krullDimLE_one_iff.mp ‹_› p ‹_› with hp | hp
    · have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
      have : IsArtinianRing (Localization.AtPrime p) :=
        IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
      exact (maximalIdeal _).regularAlgebraMap_adicCompletion_of_isAdicComplete
    · obtain rfl := IsLocalRing.eq_maximalIdeal hp
      have := (maximalIdeal R).regularAlgebraMap_adicCompletion_of_isAdicComplete
      exact (IsLocalization.atUnits R (maximalIdeal R).primeCompl
          (S := Localization.AtPrime (maximalIdeal R))
          fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx).toRingEquiv
        |>.regularAlgebraMap_adicCompletion (map_ringEquiv_maximalIdeal _)

end IsGRing

/-- The G-ring condition can be checked on a principal open cover. -/
theorem isGRing_iff_of_span_eq_top {R : Type u} [CommRing R] {s : Set R}
    (hs : Ideal.span s = ⊤) :
    IsGRing R ↔ ∀ f ∈ s, IsGRing (Localization.Away f) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦
    ⟨isNoetherianRing_of_span_eq_top hs fun f hf ↦ (h f hf).isNoetherianRing, ?_⟩⟩
  intro p hp
  obtain ⟨f, hf, q, rfl⟩ := p.exists_comap_away_of_span_eq_top hs
  let e := (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers f) q.asIdeal).symm.toRingEquiv
  have := h f hf
  exact e.regularAlgebraMap_adicCompletion
    (map_ringEquiv_maximalIdeal _)

/-! ### Checks -/

/-- A field is a G-ring. -/
example (k : Type u) [Field k] : IsGRing k := inferInstance

/-- The zero ring is a G-ring. -/
example (k : Type u) [Field k] : IsGRing (k ⧸ (⊤ : Ideal k)) := inferInstance

/-- The dual numbers `k[ε]/(ε²)` are a G-ring: being a G-ring does not require reducedness. -/
example (k : Type u) [Field k] : IsGRing (TrivSqZeroExt k k) := inferInstance

/-- The power series ring `k⟦X⟧` over a field, a complete discrete valuation ring, is a G-ring. -/
example (k : Type u) [Field k] : IsGRing k⟦X⟧ :=
  have : IsAdicComplete (maximalIdeal k⟦X⟧) k⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  .of_isAdicComplete

end TauCeti.Excellence
