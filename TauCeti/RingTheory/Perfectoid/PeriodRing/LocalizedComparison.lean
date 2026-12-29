/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer.Factor
public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCris
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax

/-!
# Comparison of the period rings `B_cris` and `B_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The Frobenius factorization
`B⁺_max → B⁺_cris` extends to a map `ψ : B_max → B_cris` for every `R`, because it sends nonzero
periods to nonzero periods. Suppose that the kernel of Fontaine's map `θ : W(R♭) → R` is generated
by an element `ξ` such that `p, ξ` is a weakly regular pair. Then `B⁺_cris → B⁺_max` is injective,
and it extends to a map `ι : B_cris → B_max`. Both composites of `ι` and `ψ` are the Frobenius
endomorphisms. So `φ(B_max) ⊆ B_cris ⊆ B_max`, and `ι` induces an isomorphism of the
`ℚ_p`-subalgebras fixed by Frobenius. If `R` is a domain, `ι` is injective.

Let `Γ` be a monoid acting on `B_cris` and `B_max` such that `ι` and `ψ` are equivariant, for
instance through a group acting on `R`. For a `ℚ_p`-linear representation of `Γ`, the comparison map
of `B_cris` is surjective if and only if that of `B_max` is.

## Main definitions

* `toBMax p h : B_cris → B_max`: the comparison map.
* `frobeniusToBCris p R : B_max → B_cris`: the factorization of the Frobenius.
* `bMaxFrobeniusEqualizerEquiv p h`: the isomorphism `B_cris^{φ=1} ≃ B_max^{φ=1}` of
  `ℚ_p`-algebras.

## Main results

* `toBMax_frobeniusToBCris`, `frobeniusToBCris_toBMax`: the composites are the Frobenius
  endomorphisms.
* `range_frobenius_subset_range_toBMax`: the inclusion `φ(B_max) ⊆ ι(B_cris)`.
* `toBMax_injective`: injectivity.
* `toBMax_map`, `frobeniusToBCris_map`, `toBMax_smul`, `frobeniusToBCris_smul`: naturality and
  equivariance.
* `map_bCrisFrobeniusEqualizer_toBMax`: the image of the Frobenius-fixed subalgebra.
* `periodComparison_bCris_surjective_iff`: the criterion for representations.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2; author-posted copy, p. 24: `B_cris = B⁺_cris[1/t]`,
  `B_max = B⁺_max[1/t]` and `φ(B_max) ⊂ B_cris ⊂ B_max`.
-/

public noncomputable section

open _root_.WittVector RingTheory.Sequence

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

section FrobeniusToBCris

variable (R) in
/-- The factorization `B_max → B_cris` of the Frobenius of `B_max`: the extension of
`frobeniusToBCrisPlus`, which sends nonzero periods to nonzero periods. No hypothesis on `R` is
needed.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Through the
presentation equivalences, transport the comparison maps and Frobenius factorizations to the
canonical carriers." -/
def frobeniusToBCris : BMax p R →ₐ[ℚ_[p]] BCris p R :=
  Localization.nonzeroClosureMap (frobeniusToBCrisPlus p R) mapsTo_frobeniusToBCrisPlus_periodLine

variable (R) in
/-- `frobeniusToBCris` is the localization of `frobeniusToBCrisPlus`. -/
theorem frobeniusToBCris_def : frobeniusToBCris p R = Localization.nonzeroClosureMap
    (frobeniusToBCrisPlus p R) mapsTo_frobeniusToBCrisPlus_periodLine := (rfl)

/-- `frobeniusToBCris` extends `frobeniusToBCrisPlus`. This is not a simp lemma, because `simp`
times out on its left-hand side while searching for unrelated instances. -/
theorem frobeniusToBCris_algebraMap (y : BMaxPlus p R) :
    frobeniusToBCris p R (algebraMap (BMaxPlus p R) (BMax p R) y) =
      algebraMap (BCrisPlus p R) (BCris p R) (frobeniusToBCrisPlus p R y) :=
  Localization.nonzeroClosureMap_algebraMap ..

/-- `frobeniusToBCris` extends the Witt vector Frobenius. -/
@[simp]
theorem frobeniusToBCris_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobeniusToBCris p R (algebraMap (WittVector p (PreTilt R p)) (BMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCris p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (BMaxPlus p R), frobeniusToBCris_algebraMap,
    frobeniusToBCrisPlus_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- `frobeniusToBCris` is the only ring homomorphism which extends `frobeniusToBCrisPlus`. -/
theorem eq_frobeniusToBCris {g : BMax p R →+* BCris p R}
    (hg : ∀ y, g (algebraMap (BMaxPlus p R) (BMax p R) y) =
      algebraMap (BCrisPlus p R) (BCris p R) (frobeniusToBCrisPlus p R y)) :
    g = frobeniusToBCris p R :=
  Localization.eq_nonzeroClosureMap _ mapsTo_frobeniusToBCrisPlus_periodLine hg

/-- `frobeniusToBCris` is natural in the ring. -/
theorem frobeniusToBCris_map (f : R →+* S)
    (hc : Set.MapsTo (BCrisPlus.map p f)
      {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})
    (hm : Set.MapsTo (BMaxPlus.map p f)
      {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0})
    (y : BMax p R) :
    frobeniusToBCris p S (BMax.map p f hm y) = BCris.map p f hc (frobeniusToBCris p R y) := by
  rw [frobeniusToBCris_def, frobeniusToBCris_def, BMax.map_def, BCris.map_def]
  exact Localization.nonzeroClosureMap_comm hm mapsTo_frobeniusToBCrisPlus_periodLine
    mapsTo_frobeniusToBCrisPlus_periodLine hc (frobeniusToBCrisPlus_map p f) y

/-- The Frobenius factorization `B_max → B_cris` is equivariant for a group acting on `R`. -/
theorem frobeniusToBCris_smul {G : Type*} [Group G] [MulSemiringAction G R] (g : G) (y : BMax p R) :
    frobeniusToBCris p R (g • y) = g • frobeniusToBCris p R y :=
  frobeniusToBCris_map p _ _ _ y

end FrobeniusToBCris

section ToBMax

variable (h : ∃ ξ : WittVector p (PreTilt R p), RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} ∧
  IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ])

/-- The comparison map `B_cris → B_max`, for a ring `R` such that `ker θ` is generated by an element
`ξ` with `p, ξ` weakly regular. It extends the comparison map `B⁺_cris → B⁺_max`, which is injective
under this hypothesis and therefore sends nonzero periods to nonzero periods.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Construct the
compatible injective maps `A_cris→A_max`, `B_cris⁺→B_max⁺→B_dR⁺` and `B_cris→B_max→B_dR`." -/
def toBMax : BCris p R →ₐ[ℚ_[p]] BMax p R :=
  Localization.nonzeroClosureMap (toBMaxPlus p R)
    (mapsTo_toBMaxPlus_periodLine_of_injective (toBMaxPlus_injective p h))

/-- `toBMax` is the localization of `toBMaxPlus`. -/
theorem toBMax_def : toBMax p h = Localization.nonzeroClosureMap (toBMaxPlus p R)
    (mapsTo_toBMaxPlus_periodLine_of_injective (toBMaxPlus_injective p h)) := (rfl)

/-- `toBMax` extends `toBMaxPlus`. This is not a simp lemma, because `simp` times out on its
left-hand side while searching for unrelated instances. -/
theorem toBMax_algebraMap (x : BCrisPlus p R) :
    toBMax p h (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BMaxPlus p R) (BMax p R) (toBMaxPlus p R x) :=
  Localization.nonzeroClosureMap_algebraMap ..

/-- The comparison map `B_cris → B_max` is the identity on `A_inf`. -/
@[simp]
theorem toBMax_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    toBMax p h (algebraMap (WittVector p (PreTilt R p)) (BCris p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMax p R) w := by
  rw [IsScalarTower.algebraMap_apply _ (BCrisPlus p R), toBMax_algebraMap,
    toBMaxPlus_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- The comparison map `B_cris → B_max` is the only ring homomorphism which extends
`B⁺_cris → B⁺_max`. -/
theorem eq_toBMax {g : BCris p R →+* BMax p R}
    (hg : ∀ x, g (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BMaxPlus p R) (BMax p R) (toBMaxPlus p R x)) : g = toBMax p h :=
  Localization.eq_nonzeroClosureMap _ _ hg

/-- If moreover `R` is a domain, the comparison map `B_cris → B_max` is injective. -/
theorem toBMax_injective [IsDomain R] : Function.Injective (toBMax p h) :=
  have ⟨ξ, hξ, _⟩ := h
  Localization.nonzeroClosureMap_injective _ (toBMaxPlus_injective p h)
    (BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p ⟨ξ, hξ⟩)

/-- The composite `B_max → B_cris → B_max` is the Frobenius of `B_max`. -/
@[simp]
theorem toBMax_frobeniusToBCris (y : BMax p R) :
    toBMax p h (frobeniusToBCris p R y) = BMax.frobenius p R y := by
  rw [toBMax_def, frobeniusToBCris_def, BMax.frobenius_def]
  exact Localization.nonzeroClosureMap_apply_eq _ _ _ (toBMaxPlus_frobeniusToBCrisPlus p) y

/-- The composite `B_cris → B_max → B_cris` is the Frobenius of `B_cris`. -/
@[simp]
theorem frobeniusToBCris_toBMax (x : BCris p R) :
    frobeniusToBCris p R (toBMax p h x) = BCris.frobenius p R x := by
  rw [toBMax_def, frobeniusToBCris_def, BCris.frobenius_def]
  exact Localization.nonzeroClosureMap_apply_eq _ _ _ (frobeniusToBCrisPlus_toBMaxPlus p) x

/-- The comparison map `B_cris → B_max` commutes with the Frobenius endomorphisms. -/
theorem frobenius_toBMax (x : BCris p R) :
    BMax.frobenius p R (toBMax p h x) = toBMax p h (BCris.frobenius p R x) := by
  rw [← frobeniusToBCris_toBMax p h, toBMax_frobeniusToBCris]

/-- The Frobenius of `B_max` has image in the image of `B_cris`. -/
theorem range_frobenius_subset_range_toBMax :
    Set.range (BMax.frobenius p R) ⊆ Set.range (toBMax p h) :=
  Set.range_subset_iff.mpr fun y ↦ ⟨frobeniusToBCris p R y, toBMax_frobeniusToBCris p h y⟩

variable (h' : ∃ ξ : WittVector p (PreTilt S p),
  RingHom.ker (fontaineTheta S p) = Ideal.span {ξ} ∧
    IsWeaklyRegular (WittVector p (PreTilt S p)) [(p : WittVector p (PreTilt S p)), ξ])

/-- The comparison map `B_cris → B_max` is natural in the ring. -/
theorem toBMax_map (f : R →+* S)
    (hc : Set.MapsTo (BCrisPlus.map p f)
      {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})
    (hm : Set.MapsTo (BMaxPlus.map p f)
      {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0})
    (x : BCris p R) :
    toBMax p h' (BCris.map p f hc x) = BMax.map p f hm (toBMax p h x) := by
  rw [toBMax_def, toBMax_def, BMax.map_def, BCris.map_def]
  exact Localization.nonzeroClosureMap_comm hc _ _ hm (toBMaxPlus_map p f) x

/-- The comparison map `B_cris → B_max` is equivariant for a group acting on `R`. -/
theorem toBMax_smul {G : Type*} [Group G] [MulSemiringAction G R] (g : G) (x : BCris p R) :
    toBMax p h (g • x) = g • toBMax p h x :=
  toBMax_map p h h _ _ _ x

end ToBMax

section FrobeniusFixed

variable (h : ∃ ξ : WittVector p (PreTilt R p), RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} ∧
  IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ])

local notation "B_cris^φ" => AlgHom.equalizer (BCris.frobenius p R) (AlgHom.id ℚ_[p] (BCris p R))
local notation "B_max^φ" => AlgHom.equalizer (BMax.frobenius p R) (AlgHom.id ℚ_[p] (BMax p R))

/-- The maps `toBMax` and `frobeniusToBCris` restrict to inverse isomorphisms of `ℚ_p`-algebras
`B_cris^{φ=1} ≃ B_max^{φ=1}`.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Through the
presentation equivalences, transport the comparison maps and Frobenius factorizations to the
canonical carriers." -/
def bMaxFrobeniusEqualizerEquiv : B_cris^φ ≃ₐ[ℚ_[p]] B_max^φ :=
  AlgHom.equalizerIdEquivOfFactor (toBMax p h) (frobeniusToBCris p R) (toBMax_frobeniusToBCris p h)
    (frobeniusToBCris_toBMax p h)

/-- The isomorphism of Frobenius-fixed subalgebras is given by `toBMax`. -/
@[simp]
theorem coe_bMaxFrobeniusEqualizerEquiv_apply (x : B_cris^φ) :
    (bMaxFrobeniusEqualizerEquiv p h x : BMax p R) = toBMax p h x :=
  AlgHom.coe_equalizerIdEquivOfFactor_apply _ _ _ _ x

/-- The inverse isomorphism of Frobenius-fixed subalgebras is given by `frobeniusToBCris`. -/
@[simp]
theorem coe_bMaxFrobeniusEqualizerEquiv_symm_apply (y : B_max^φ) :
    ((bMaxFrobeniusEqualizerEquiv p h).symm y : BCris p R) = frobeniusToBCris p R y :=
  AlgHom.coe_equalizerIdEquivOfFactor_symm_apply _ _ _ _ y

/-- The image under `toBMax` of the Frobenius-fixed subalgebra of `B_cris` is that of `B_max`. -/
theorem map_bCrisFrobeniusEqualizer_toBMax : (B_cris^φ).map (toBMax p h) = B_max^φ :=
  AlgHom.map_equalizer_id_eq_of_factor (toBMax p h) (frobeniusToBCris p R)
    (toBMax_frobeniusToBCris p h) (frobeniusToBCris_toBMax p h)

end FrobeniusFixed

section Representation

variable (h : ∃ ξ : WittVector p (PreTilt R p), RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} ∧
  IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ])
  {G : Type*} [Group G] [MulSemiringAction G R] {Γ : Type*} [Monoid Γ] (j : Γ →* G)
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

include h in
/-- Surjectivity half of the maximal-period criterion. Let `ker θ` be generated by an element `ξ`
with `p, ξ` weakly regular, and let `Γ` act on the period rings through a homomorphism `j` to a
group acting on `R`. For a `ℚ_p`-linear action of `Γ` on `V`, the comparison map of `B_cris` is
surjective if and only if the comparison map of `B_max` is, for any rings `E` and `E'` of invariant
scalars acting compatibly on the two period rings. -/
theorem periodComparison_bCris_surjective_iff (ρ : Representation ℚ_[p] Γ V) :
    letI := MulSemiringAction.compHom (BCris p R) j
    letI := MulSemiringAction.compHom (BMax p R) j
    haveI : SMulCommClass Γ ℚ_[p] (BCris p R) := SMul.comp.smulCommClass j
    haveI : SMulCommClass Γ ℚ_[p] (BMax p R) := SMul.comp.smulCommClass j
    ∀ (E E' : Type*) [CommSemiring E] [Algebra E (BCris p R)]
      [SMulCommClass ℚ_[p] E (BCris p R)] [SMulCommClass Γ E (BCris p R)]
      [CommSemiring E'] [Algebra E' (BMax p R)]
      [SMulCommClass ℚ_[p] E' (BMax p R)] [SMulCommClass Γ E' (BMax p R)],
      Function.Surjective (ρ.periodComparison (BCris p R) E) ↔
        Function.Surjective (ρ.periodComparison (BMax p R) E') := by
  let := MulSemiringAction.compHom (BCris p R) j
  let := MulSemiringAction.compHom (BMax p R) j
  have : SMulCommClass Γ ℚ_[p] (BCris p R) := SMul.comp.smulCommClass j
  have : SMulCommClass Γ ℚ_[p] (BMax p R) := SMul.comp.smulCommClass j
  intro E E' _ _ _ _ _ _ _ _
  exact Representation.periodComparison_surjective_iff_of_algHom ρ (toBMax p h)
    (fun γ x ↦ (toBMax_smul p h (j γ) x).symm) E E' (frobeniusToBCris p R)
    fun γ y ↦ (frobeniusToBCris_smul p (j γ) y).symm

end Representation

end TauCeti.Perfectoid.Canonical
