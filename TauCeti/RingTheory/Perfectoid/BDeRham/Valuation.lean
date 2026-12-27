/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.BDeRham
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
public import TauCeti.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.RingTheory.Valuation.AdicSeparated
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.Algebra.Field.Equiv
public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.ValuedField
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.RegularPrincipal

/-!
# The native de Rham valuation ring

For any `p`-adically complete commutative ring `R` in which `p` is not a unit, this file provides
the canonical ring homomorphism `toBDeRhamPlus : W(R♭) →+* BDeRhamPlus R p` and the
`isLocalization_bDeRham` instance identifying `BDeRham R p` as the localization of `BDeRhamPlus R p`
at the submonoid of kernel generators (and `isLocalization_away_bDeRham` when the kernel is
principal). It proves that `toBDeRhamPlus` intertwines
`fontaineThetaBDeRhamPlus` with `fontaineTheta` (`fontaineThetaBDeRhamPlus_toBDeRhamPlus`), and
that a generator of `ker (fontaineTheta R p)` maps to a generator of
`ker (fontaineThetaBDeRhamPlus R p)` (`ker_fontaineThetaBDeRhamPlus_eq_span`) that becomes a unit
in `BDeRham R p` (`isUnit_algebraMap_toBDeRhamPlus`). When moreover `BDeRhamPlus R p` is a discrete
valuation ring with maximal ideal the kernel of `θ`, the map `BDeRhamPlus R p → BDeRham R p` is
injective (`algebraMap_bDeRhamPlus_injective`).

For a `p`-adically complete valuation ring of an algebraically closed characteristic-zero field,
Mathlib's `BDeRhamPlus` is a discrete valuation domain whose maximal ideal is the kernel of `θ`
(`maximalIdeal_bDeRhamPlus_of_isAlgClosed`), and `BDeRham` is a field (`bDeRham_isField`) of
characteristic zero (`bDeRham_charZero`). In particular,
this applies to the valuation ring of any complete algebraically closed field over `ℚ_p`.
The residue
map `bDeRhamPlusResidue`, defined for every ring `C = R[1/p]`, is obtained by extending the
localized Fontaine map through its kernel-adic completion.
The argument uses a regular generator of the integral Fontaine kernel; no choice of
cyclotomic roots is needed.

The plus carrier and its localization `B_dR` are `ℚ_p`-algebras, through `ℤ_p = W(𝔽_p) → W(R♭)`
(`bDeRhamPlusPadicAlgebra`, `bDeRhamPadicAlgebra`), and `bDeRhamPlusResidue` is `ℚ_p`-linear
(`bDeRhamPlusResidue_comp_algebraMap_padic`). A nonzerodivisor `ξ` generating the kernel of
`θ : W(R♭) → R` stays a nonzerodivisor in the plus carrier (`isRegular_toBDeRhamPlus`), and then
`B_dR⁺ → B_dR` is injective (`algebraMap_bDeRhamPlus_injective_of_isRegular`). Over a nonzero
integral perfectoid ring every generator of the kernel of `θ` on the plus carrier is a
nonzerodivisor, and `B_dR⁺ → B_dR` is injective
(`TauCeti.Perfectoid.IsIntegralPerfectoid.isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span`,
`TauCeti.Perfectoid.IsIntegralPerfectoid.algebraMap_bDeRhamPlus_injective`); it becomes a unit in
`B_dR`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span`).
The plus carrier also has a rational-algebra structure and is complete for its extended
Fontaine kernel when the localized kernel is finitely generated, in particular over a
complete perfectoid field and over an integral perfectoid ring. For a characteristic-zero
perfectoid field, the plus carrier is a discrete valuation domain with maximal ideal equal to
the Fontaine kernel.

These are algebraic statements. The canonical period topologies, Galois actions and the
logarithmic uniformizer are separate constructions.

## Provenance

The valuation argument adapts `New.Period.BdRPlus.isUnit_iff`,
`New.Period.BdRPlus.exists_associated_xi_pow`, `New.Period.BdRPlus.prime_xi` and the domain/DVR
instances from `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the principal-completion argument is generalized and applied to Mathlib's native
completion of `A_inf[1/p]`, for any `p`-adically complete valuation ring with algebraically
closed characteristic-zero fraction field.
The field statement uses Mathlib's native localization at all kernel generators.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994),
  §§1.5.1–1.5.2 and §1.5.5, pp. 71–73.
-/

public section

open Ideal WittVector TauCeti.Perfectoid
open scoped nonZeroDivisors NormedField Valued

namespace TauCeti

section General

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The native plus carrier has the algebra structure of its defining completion. -/
noncomputable instance bDeRhamPlusAlgebra :
    Algebra (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) :=
  inferInstanceAs (Algebra _ (AdicCompletion _ _))

/-- The native de Rham localization is a commutative ring. -/
noncomputable instance bDeRhamCommRing : CommRing (BDeRham R p) :=
  inferInstanceAs (CommRing (Localization _))

/-- The native de Rham localization is an algebra over the plus carrier. -/
noncomputable instance bDeRhamAlgebra : Algebra (BDeRhamPlus R p) (BDeRham R p) :=
  inferInstanceAs (Algebra _ (Localization _))

/-- The submonoid of `BDeRhamPlus R p` generated by images of principal generators of
`ker (fontaineThetaInvertP R p)`, inverted to form `BDeRham R p`. -/
noncomputable def bDeRhamSubmonoid : Submonoid (BDeRhamPlus R p) :=
  Submonoid.closure (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
    {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}})

/-- Definitional equation for `bDeRhamSubmonoid R p`. -/
theorem bDeRhamSubmonoid_def :
    bDeRhamSubmonoid R p =
      Submonoid.closure (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
        {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}}) := by
  unfold bDeRhamSubmonoid; rfl

/-- Every principal generator of `ker (fontaineThetaInvertP R p)` maps into
`bDeRhamSubmonoid R p`. -/
theorem mem_bDeRhamSubmonoid_of_ker_eq_span {a : Localization.Away (p : WittVector p (PreTilt R p))}
    (ha : RingHom.ker (fontaineThetaInvertP R p) = span {a}) :
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ a ∈ bDeRhamSubmonoid R p :=
  Submonoid.subset_closure ⟨a, ha, rfl⟩

/-- The native de Rham localization is the localization of `BDeRhamPlus R p` at
`bDeRhamSubmonoid R p`. -/
noncomputable instance isLocalization_bDeRham :
    IsLocalization (bDeRhamSubmonoid R p) (BDeRham R p) :=
  Localization.isLocalization

/-- When `RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξ}`, Mathlib's `BDeRham R p` is a
localization of `BDeRhamPlus R p` away from the image of `ξ`. -/
theorem isLocalization_away_bDeRham {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ}) :
    IsLocalization.Away (R := BDeRhamPlus R p)
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ : BDeRhamPlus R p)
      (BDeRham R p) := by
  let t : BDeRhamPlus R p := AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ
  have hle : Submonoid.powers t ≤ bDeRhamSubmonoid R p :=
    Submonoid.powers_le.mpr (mem_bDeRhamSubmonoid_of_ker_eq_span R p hI)
  have hdvd : ∀ m ∈ bDeRhamSubmonoid R p, ∃ s ∈ Submonoid.powers t, m ∣ s := by
    intro m hm
    rw [bDeRhamSubmonoid_def] at hm
    refine Submonoid.closure_induction (motive := fun y _ ↦ ∃ s ∈ Submonoid.powers t, y ∣ s)
      ?_ ⟨1, one_mem _, dvd_rfl⟩ ?_ hm
    · rintro _ ⟨a, ha, rfl⟩
      have hξa : a ∣ ξ := Ideal.mem_span_singleton.mp (ha ▸ hI ▸ Ideal.subset_span rfl)
      have hdvd' :
          AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ a ∣
            AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ := by
        simpa [AdicCompletion.algebraMap_apply] using
          map_dvd (algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
            (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
              (Localization.Away (p : WittVector p (PreTilt R p))))) hξa
      exact ⟨t, Submonoid.mem_powers t, hdvd'⟩
    · rintro x y _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
      exact ⟨s₁ * s₂, mul_mem hs₁ hs₂, mul_dvd_mul h₁ h₂⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers t) (bDeRhamSubmonoid R p) hle
    hdvd).mpr (isLocalization_bDeRham R p)

local instance : IsLocalization.Away ((fontaineTheta R p) p) (Localization.Away (p : R)) := by
  simpa only [map_natCast] using
    (inferInstance : IsLocalization.Away (p : R) (Localization.Away (p : R)))

private theorem fontaineThetaInvertP_eq_map :
    fontaineThetaInvertP R p =
      IsLocalization.Away.map (Localization.Away (p : WittVector p (PreTilt R p)))
        (Localization.Away (p : R)) (fontaineTheta R p) p := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext x
  simp [fontaineThetaInvertP, IsLocalization.Away.map, Localization.awayLift]

/-- Inverting `p` localizes Fontaine's kernel. -/
theorem ker_fontaineThetaInvertP : RingHom.ker (fontaineThetaInvertP R p) =
    (RingHom.ker (fontaineTheta R p)).map
      (algebraMap _ (Localization.Away (p : WittVector p (PreTilt R p)))) := by
  rw [fontaineThetaInvertP_eq_map]
  exact IsLocalization.ker_map _ _ (by simp)

/-- A generator `ξ` of `ker (fontaineTheta R p)` maps to a generator of
`ker (fontaineThetaInvertP R p)`. -/
theorem ker_fontaineThetaInvertP_eq_span {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaInvertP R p) =
      span {(algebraMap (WittVector p (PreTilt R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) ξ)} := by
  rw [ker_fontaineThetaInvertP, hξ, map_span, Set.image_singleton]

/-- If `ker (fontaineTheta R p)` is finitely generated, so is `ker (fontaineThetaInvertP R p)`. -/
theorem fg_ker_fontaineThetaInvertP (h : (RingHom.ker (fontaineTheta R p)).FG) :
    (RingHom.ker (fontaineThetaInvertP R p)).FG :=
  ker_fontaineThetaInvertP R p ▸ h.map _

/-- Surjectivity of Fontaine's map survives inversion of `p`. -/
theorem surjective_fontaineThetaInvertP (h : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (fontaineThetaInvertP R p) := by
  rw [fontaineThetaInvertP_eq_map]
  apply (IsLocalization.Away.map_surjective_iff _ _ _ _).mpr
  intro a
  obtain ⟨b, hb⟩ := h a
  exact ⟨b, 0, by simpa using hb⟩

/-- Fontaine's map on the native de Rham plus carrier, with values in `R[1/p]`. -/
noncomputable def fontaineThetaBDeRhamPlus :
    BDeRhamPlus R p →+* Localization.Away (p : R) :=
  (fontaineThetaInvertP R p).kerLift.comp
    (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))).toRingHom

/-- The extended Fontaine map agrees with the original map on `A_inf[1/p]`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_of
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThetaBDeRhamPlus R p
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
        fontaineThetaInvertP R p x := (rfl)

/-- The extended Fontaine map is surjective whenever the integral Fontaine map is. -/
theorem surjective_fontaineThetaBDeRhamPlus
    (h : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (fontaineThetaBDeRhamPlus R p) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_fontaineThetaInvertP R p h x
  exact ⟨AdicCompletion.of _ _ y, rfl⟩

/-- The extended Fontaine kernel is the kernel of the first completion projection. -/
theorem ker_fontaineThetaBDeRhamPlus :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) =
      RingHom.ker (AdicCompletion.evalOneₐ
        (RingHom.ker (fontaineThetaInvertP R p))).toRingHom := by
  exact RingHom.ker_comp_of_injective _ (RingHom.kerLift_injective _)

/-- If `ker (fontaineThetaInvertP R p)` is finitely generated, the extended Fontaine kernel
`ker (fontaineThetaBDeRhamPlus R p)` is the ideal of `BDeRhamPlus R p` generated by it. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_map
    (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG) :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) =
      (RingHom.ker (fontaineThetaInvertP R p)).map (algebraMap _ (BDeRhamPlus R p)) :=
  (ker_fontaineThetaBDeRhamPlus R p).trans (AdicCompletion.ker_evalOneₐ_eq_map _ hfg)

/-- If `ker (fontaineThetaInvertP R p)` is finitely generated, the `n`-th power of the extended
Fontaine kernel is the ideal of `BDeRhamPlus R p` generated by `ker (fontaineThetaInvertP R p) ^ n`.
-/
theorem ker_fontaineThetaBDeRhamPlus_pow_eq_map (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG)
    (n : ℕ) :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) ^ n =
      (RingHom.ker (fontaineThetaInvertP R p) ^ n).map (algebraMap _ (BDeRhamPlus R p)) := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_map R p hfg, Ideal.map_pow]

/-- If `evalOneₐ (ker (fontaineThetaInvertP R p)) z` is represented by `x`, then
`fontaineThetaBDeRhamPlus R p z = fontaineThetaInvertP R p x`. -/
theorem fontaineThetaBDeRhamPlus_eq_of_evalOneₐ (z : BDeRhamPlus R p)
    (x : Localization.Away (p : WittVector p (PreTilt R p)))
    (hx : AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) z =
      Ideal.Quotient.mk (RingHom.ker (fontaineThetaInvertP R p)) x) :
    fontaineThetaBDeRhamPlus R p z = fontaineThetaInvertP R p x :=
  (congrArg (fontaineThetaInvertP R p).kerLift hx).trans (RingHom.kerLift_mk _ x)

/-- The canonical ring homomorphism `W(R♭) →+* BDeRhamPlus R p`. -/
noncomputable def toBDeRhamPlus : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)).comp
    (algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : WittVector p (PreTilt R p))))

/-- Evaluation of `toBDeRhamPlus` as the composite `W(R♭) → W(R♭)[1/p] → BDeRhamPlus R p`. -/
theorem toBDeRhamPlus_apply (x : WittVector p (PreTilt R p)) :
    toBDeRhamPlus R p x =
      algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) x) :=
  (rfl)

/-- `toBDeRhamPlus` agrees with `AdicCompletion.of` on the image of `W(R♭)` in `W(R♭)[1/p]`. -/
theorem toBDeRhamPlus_eq_of (x : WittVector p (PreTilt R p)) :
    toBDeRhamPlus R p x =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p))
        (Localization.Away (p : WittVector p (PreTilt R p)))
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) x) := by
  rw [toBDeRhamPlus_apply]
  exact (AdicCompletion.algebraMap_apply (RingHom.ker (fontaineThetaInvertP R p)) _).trans
    (by rw [Algebra.algebraMap_self, RingHom.id_apply])

/-- `fontaineThetaBDeRhamPlus` intertwines `toBDeRhamPlus` with `fontaineTheta`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_toBDeRhamPlus (x : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (toBDeRhamPlus R p x) =
      algebraMap R (Localization.Away (p : R)) (fontaineTheta R p x) := by
  rw [toBDeRhamPlus_eq_of, fontaineThetaBDeRhamPlus_of, fontaineThetaInvertP_eq_map,
    IsLocalization.Away.map, IsLocalization.map_eq]

section Residue

variable (C : Type*) [CommRing C] [Algebra R C] [IsLocalization.Away (p : R) C]

/-- The identification of `R[1/p]` with a given localization `C` of `R` away from `p`, such as the
ambient field of a valuation subring. -/
noncomputable def bDeRhamPlusResidueEquiv : Localization.Away (p : R) ≃ₐ[R] C :=
  IsLocalization.algEquiv (Submonoid.powers (p : R)) (Localization.Away (p : R)) C

/-- **Fontaine's map with values in a ring `C = R[1/p]`**: the map `BDeRhamPlus R p → R[1/p]`
followed by the identification of `R[1/p]` with a given localization `C` of `R` away from `p`, such
as the ambient field of a valuation subring. -/
noncomputable def bDeRhamPlusResidue : BDeRhamPlus R p →+* C :=
  (bDeRhamPlusResidueEquiv R p C).toRingHom.comp (fontaineThetaBDeRhamPlus R p)

/-- The residue map is Fontaine's map to `R[1/p]` followed by the identification `R[1/p] ≃ C`. -/
theorem bDeRhamPlusResidue_apply (x : BDeRhamPlus R p) :
    bDeRhamPlusResidue R p C x = IsLocalization.algEquiv (Submonoid.powers (p : R))
      (Localization.Away (p : R)) C (fontaineThetaBDeRhamPlus R p x) := (rfl)

/-- The residue equivalence identifies the residue map with the localized Fontaine map. -/
@[simp]
theorem bDeRhamPlusResidueEquiv_apply (x : BDeRhamPlus R p) :
    bDeRhamPlusResidueEquiv R p C (fontaineThetaBDeRhamPlus R p x) =
      bDeRhamPlusResidue R p C x := (rfl)

/-- The inverse residue equivalence recovers the native Fontaine map. -/
@[simp]
theorem bDeRhamPlusResidueEquiv_symm_apply (x : BDeRhamPlus R p) :
    (bDeRhamPlusResidueEquiv R p C).symm (bDeRhamPlusResidue R p C x) =
      fontaineThetaBDeRhamPlus R p x :=
  (bDeRhamPlusResidueEquiv R p C).symm_apply_apply _

/-- On Witt vectors, the residue map is Fontaine's integral map followed by the structure map
`R → C`. -/
@[simp]
theorem bDeRhamPlusResidue_toBDeRhamPlus (x : WittVector p (PreTilt R p)) :
    bDeRhamPlusResidue R p C (toBDeRhamPlus R p x) = algebraMap R C (fontaineTheta R p x) := by
  rw [bDeRhamPlusResidue_apply, fontaineThetaBDeRhamPlus_toBDeRhamPlus, AlgEquiv.commutes]

/-- Passing from `R[1/p]` to `C` does not change the kernel of Fontaine's map. -/
@[simp]
theorem ker_bDeRhamPlusResidue :
    RingHom.ker (bDeRhamPlusResidue R p C) = RingHom.ker (fontaineThetaBDeRhamPlus R p) :=
  RingHom.ker_comp_of_injective _ (AlgEquiv.injective _)

/-- The residue map is surjective whenever the integral Fontaine map is. -/
theorem surjective_bDeRhamPlusResidue (h : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (bDeRhamPlusResidue R p C) :=
  (bDeRhamPlusResidueEquiv R p C).surjective.comp
    (surjective_fontaineThetaBDeRhamPlus R p h)

end Residue

/-- A generator `ξ` of `ker (fontaineTheta R p)` generates `ker (fontaineThetaBDeRhamPlus R p)`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {toBDeRhamPlus R p ξ} := by
  have hI := ker_fontaineThetaInvertP_eq_span R p hξ
  have hmap := congrArg (Ideal.map (algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
    (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p)))))) hI
  rw [map_span, Set.image_singleton, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, ← toBDeRhamPlus_eq_of] at hmap
  exact (ker_fontaineThetaBDeRhamPlus_eq_map R p (hI ▸ Submodule.fg_span_singleton _)).trans hmap

/-- A generator `ξ` of `ker (fontaineTheta R p)` becomes a unit in `BDeRham R p`. -/
theorem isUnit_algebraMap_toBDeRhamPlus {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) (toBDeRhamPlus R p ξ)) := by
  have hI : RingHom.ker (fontaineThetaInvertP R p) =
      span {(algebraMap (WittVector p (PreTilt R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) ξ)} :=
    ker_fontaineThetaInvertP_eq_span R p hξ
  exact IsLocalization.map_units (M := bDeRhamSubmonoid R p) (BDeRham R p)
    ⟨toBDeRhamPlus R p ξ, toBDeRhamPlus_eq_of R p ξ ▸ mem_bDeRhamSubmonoid_of_ker_eq_span R p hI⟩

/-- `p` is invertible in the native de Rham plus ring, an algebra over `W(R♭)[1/p]`. -/
theorem isUnit_natCast_bDeRhamPlus : IsUnit (p : BDeRhamPlus R p) := by
  have h := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p (PreTilt R p)))
      (p : WittVector p (PreTilt R p))).map
        (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p))
  simpa only [map_natCast] using h

/-- The native de Rham plus ring is a `ℚ_p`-algebra, through `ℤ_p = W(𝔽_p) → W(R♭)`: all nonzero
`p`-adic integers become units after inverting `p`. -/
noncomputable instance bDeRhamPlusPadicAlgebra : Algebra ℚ_[p] (BDeRhamPlus R p) :=
  let f := (toBDeRhamPlus R p).comp (TauCeti.WittVector.padicIntHom p (PreTilt R p))
  (IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := f) fun y ↦ PadicInt.isUnit_map_of_ne_zero
    f (isUnit_natCast_bDeRhamPlus R p) (nonZeroDivisors.coe_ne_zero y)).toAlgebra

/-- On `ℤ_p`, the structure map `ℚ_p → B_dR⁺` is `ℤ_p = W(𝔽_p) → W(R♭) → B_dR⁺`. -/
theorem algebraMap_bDeRhamPlus_padicInt (x : ℤ_[p]) :
    algebraMap ℚ_[p] (BDeRhamPlus R p) x =
      toBDeRhamPlus R p (TauCeti.WittVector.padicIntHom p (PreTilt R p) x) :=
  IsLocalization.lift_eq (S := ℚ_[p]) (M := nonZeroDivisors ℤ_[p]) _ x

/-- **Fontaine's map to `C = R[1/p]` is `ℚ_p`-linear**: it is `c` on `ℚ_p`, for any ring
homomorphism `c : ℚ_p → C` which carries `ℤ_p` into `R`. -/
theorem bDeRhamPlusResidue_comp_algebraMap_padic {C : Type*} [CommRing C] [Algebra R C]
    [IsLocalization.Away (p : R) C] {c : ℚ_[p] →+* C} {c₀ : ℤ_[p] →+* R}
    (h : (algebraMap R C).comp c₀ = c.comp (algebraMap ℤ_[p] ℚ_[p])) :
    (bDeRhamPlusResidue R p C).comp (algebraMap ℚ_[p] (BDeRhamPlus R p)) = c := by
  -- Ring homomorphisms from `ℤ_p` to the `p`-adically separated ring `R` are unique.
  have h₀ := PadicInt.ringHom_eq_of_isHausdorff
    ((fontaineTheta R p).comp (TauCeti.WittVector.padicIntHom p (PreTilt R p))) c₀
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) <| h ▸ RingHom.ext fun y ↦ ?_
  simp only [RingHom.comp_apply, PadicInt.algebraMap_apply, algebraMap_bDeRhamPlus_padicInt,
    bDeRhamPlusResidue_toBDeRhamPlus]
  exact congr(algebraMap R C ($h₀ y))

/-- The native de Rham plus ring is a rational algebra, through its `ℚ_p`-algebra structure. -/
noncomputable instance bDeRhamPlusRatAlgebra : Algebra ℚ (BDeRhamPlus R p) :=
  ((algebraMap ℚ_[p] (BDeRhamPlus R p)).comp (algebraMap ℚ ℚ_[p])).toAlgebra

/-- The native de Rham localization is a `ℚ_p`-algebra through the plus carrier. -/
noncomputable instance bDeRhamPadicAlgebra : Algebra ℚ_[p] (BDeRham R p) :=
  ((algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp
    (algebraMap ℚ_[p] (BDeRhamPlus R p))).toAlgebra

/-- The `ℚ_p`-algebra structures on `B_dR⁺` and `B_dR` are compatible. -/
instance isScalarTower_padic_bDeRhamPlus_bDeRham :
    IsScalarTower ℚ_[p] (BDeRhamPlus R p) (BDeRham R p) :=
  .of_algebraMap_eq' rfl

/-- If `ξ` is a nonzerodivisor of `W(R♭)` generating `ker (fontaineTheta R p)`, then its image is a
nonzerodivisor of `BDeRhamPlus R p`, the completion of `W(R♭)[1/p]` along `ξ`. -/
theorem isRegular_toBDeRhamPlus {ξ : WittVector p (PreTilt R p)} (hreg : IsRegular ξ)
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) : IsRegular (toBDeRhamPlus R p ξ) := by
  let L := Localization.Away (p : WittVector p (PreTilt R p))
  have key (I : Ideal L) (hI : I = span {algebraMap _ L ξ}) :
      IsRegular (algebraMap L (AdicCompletion I L) (algebraMap _ L ξ)) := by
    subst hI
    exact .adicCompletion <| (IsLocalization.toLocalizationMap
      (Submonoid.powers (p : WittVector p (PreTilt R p))) L).map_isRegular hreg
  -- `BDeRhamPlus` is by definition the completion along the kernel, which `ξ` generates.
  exact key _ (ker_fontaineThetaInvertP_eq_span R p hξ)

/-- The native plus carrier is complete and separated for its extended Fontaine kernel
when the localized Fontaine kernel is finitely generated. -/
theorem isAdicComplete_bDeRhamPlus_of_fg
    (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG) :
    IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus R p)) (BDeRhamPlus R p) := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_map R p hfg]
  -- `BDeRhamPlus` is by definition this adic completion, with its induced ring structure.
  exact AdicCompletion.isAdicComplete_self (RingHom.ker (fontaineThetaInvertP R p)) hfg


/-- The extended Fontaine kernel is maximal when the localized kernel is finitely
generated and maximal. -/
theorem isMaximal_ker_fontaineThetaBDeRhamPlus
    (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG)
    (hm : (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal) :
    (RingHom.ker (fontaineThetaBDeRhamPlus R p)).IsMaximal := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  have : I.IsMaximal := hm
  rw [ker_fontaineThetaBDeRhamPlus_eq_map R p hfg]
  exact AdicCompletion.isMaximal_map_of_le I I le_rfl hfg

/-- The maximal ideal is the Fontaine kernel when the localized kernel is finitely
generated and maximal. -/
theorem maximalIdeal_bDeRhamPlus [IsLocalRing (BDeRhamPlus R p)]
    (hfg : (RingHom.ker (fontaineThetaInvertP R p)).FG)
    (hm : (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal) :
    IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p) :=
  (IsLocalRing.eq_maximalIdeal (isMaximal_ker_fontaineThetaBDeRhamPlus R p hfg hm)).symm

/-- When the maximal ideal is the Fontaine kernel, units are detected by their
nonzero Fontaine image. -/
theorem isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero [IsLocalRing (BDeRhamPlus R p)]
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) (x : BDeRhamPlus R p) :
    IsUnit x ↔ fontaineThetaBDeRhamPlus R p x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, hmax, RingHom.mem_ker]

/-- If the kernel of `θ : W(R♭) → R` is generated by an element `ξ` whose image in `B_dR⁺` is a
nonzerodivisor, then the map `B_dR⁺ → B_dR = B_dR⁺[1/ξ]` is injective. -/
theorem algebraMap_bDeRhamPlus_injective_of_isRegular {ξ : WittVector p (PreTilt R p)}
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) (hreg : IsRegular (toBDeRhamPlus R p ξ)) :
    Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)) := by
  rw [toBDeRhamPlus_eq_of] at hreg
  have := isLocalization_away_bDeRham R p (ker_fontaineThetaInvertP_eq_span R p hker)
  exact (IsLocalization.Away.injective_iff_isRegular _).mpr hreg

/-- Let `ξ` generate the kernel of `θ : W(R♭) → R`, and let `B_dR⁺` be a discrete valuation ring
whose maximal ideal is the kernel of `θ`. Then the map `B_dR⁺ → B_dR` is injective. -/
theorem algebraMap_bDeRhamPlus_injective [IsDomain (BDeRhamPlus R p)]
    [IsDiscreteValuationRing (BDeRhamPlus R p)] {ξ : WittVector p (PreTilt R p)}
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) :
    Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)) := by
  -- `ξ ≠ 0` in `B_dR⁺`, since it generates the maximal ideal, which is not `⊥`.
  have hξ₀ : toBDeRhamPlus R p ξ ≠ 0 := fun h ↦ IsDiscreteValuationRing.not_a_field _ <| by
    rw [hmax, ker_fontaineThetaBDeRhamPlus_eq_span R p hker, h, span_singleton_eq_bot]
  exact algebraMap_bDeRhamPlus_injective_of_isRegular R p hker
    (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hξ₀))

private theorem bDeRhamPlus_dvr_of_regular_generator
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))} (hreg : IsRegular ξ)
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hm : (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal) :
    ∃ h : IsDomain (BDeRhamPlus R p),
      @IsDiscreteValuationRing (BDeRhamPlus R p) _ h := by
  -- Express both the carrier and its derived ring structure as the defining completion.
  change ∃ h : IsDomain (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p)))),
    @IsDiscreteValuationRing (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p)))) _ h
  rw [hker]
  have : (span {ξ}).IsMaximal := hker ▸ hm
  exact ⟨AdicCompletion.isDomain_of_isMaximal_span hreg,
    AdicCompletion.isDiscreteValuationRing_of_isMaximal_span hreg⟩

end General

section IntegralPerfectoid

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Perfectoid.IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- For an integral perfectoid ring `A` in which `p` is not a unit, the kernel of the localized
Fontaine map `fontaineThetaInvertP A p` is finitely generated. -/
theorem Perfectoid.IsIntegralPerfectoid.fg_ker_fontaineThetaInvertP :
    (RingHom.ker (fontaineThetaInvertP A p)).FG :=
  TauCeti.fg_ker_fontaineThetaInvertP A p isPrincipal_ker_fontaineTheta.fg

/-- The native plus carrier of an integral perfectoid ring is complete and separated for its
Fontaine kernel. -/
instance Perfectoid.IsIntegralPerfectoid.isAdicComplete_bDeRhamPlus
    [IsAdicComplete (span {(p : A)}) A] :
    IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus A p)) (BDeRhamPlus A p) :=
  isAdicComplete_bDeRhamPlus_of_fg A p
    (Perfectoid.IsIntegralPerfectoid.fg_ker_fontaineThetaInvertP p A)

variable {p A} in
/-- A generator of the kernel of `θ` on `B_dR⁺(A)`, for a nonzero integral perfectoid ring `A`, is a
nonzerodivisor. -/
theorem Perfectoid.IsIntegralPerfectoid.isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span
    {t : BDeRhamPlus A p} (ht : RingHom.ker (fontaineThetaBDeRhamPlus A p) = span {t}) :
    IsRegular t := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have hreg := isRegular_toBDeRhamPlus A p
    (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ)) hξ
  rw [isRegular_iff_mem_nonZeroDivisors, ← span_singleton_mem_spanSubmonoid_nonZeroDivisors_iff]
    at hreg ⊢
  rwa [← ht, ker_fontaineThetaBDeRhamPlus_eq_span A p hξ]

variable {p A} in
/-- A generator of the kernel of `θ` on `B_dR⁺(A)`, for a nonzero integral perfectoid ring `A`,
becomes a unit in `B_dR(A)`. -/
theorem Perfectoid.IsIntegralPerfectoid.isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span
    {t : BDeRhamPlus A p} (ht : RingHom.ker (fontaineThetaBDeRhamPlus A p) = span {t}) :
    IsUnit (algebraMap (BDeRhamPlus A p) (BDeRham A p) t) := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have hdvd : t ∣ toBDeRhamPlus A p ξ := mem_span_singleton.mp <| by
    rw [← ht, ker_fontaineThetaBDeRhamPlus_eq_span A p hξ]
    exact mem_span_singleton_self _
  exact isUnit_of_dvd_unit (map_dvd _ hdvd) (isUnit_algebraMap_toBDeRhamPlus A p hξ)

/-- For a nonzero integral perfectoid ring `A`, the map `B_dR⁺(A) → B_dR(A)` is injective. -/
theorem Perfectoid.IsIntegralPerfectoid.algebraMap_bDeRhamPlus_injective :
    Function.Injective (algebraMap (BDeRhamPlus A p) (BDeRham A p)) := by
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact algebraMap_bDeRhamPlus_injective_of_isRegular A p hξ
    (isRegular_of_ker_fontaineThetaBDeRhamPlus_eq_span
      (ker_fontaineThetaBDeRhamPlus_eq_span A p hξ))

end IntegralPerfectoid

section AlgebraicallyClosed

variable (p : ℕ) [Fact p.Prime]
    (C : Type*) [Field C] [CharZero C] (R : ValuationSubring C)
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

variable [IsAlgClosed C]

private theorem deRham_data :
    Function.Surjective (fontaineTheta R p) ∧
    ∃ ξ : Localization.Away (p : WittVector p (PreTilt R p)), IsRegular ξ ∧
      RingHom.ker (fontaineThetaInvertP R p) = span {ξ} ∧
      (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal := by
  have : IsAbsolutelyIntegrallyClosed R :=
    IsAbsolutelyIntegrallyClosed.of_isIntegrallyClosed_of_isAlgClosed C
  obtain ⟨π, hπ⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : R)
    (Fact.out : p.Prime).pos
  have hc : IsAdicComplete (span {π}) R :=
    .of_span_singleton_pow_eq (Fact.out : p.Prime).ne_zero (by rw [hπ])
  have hp0 : (p : R) ≠ 0 := by
    intro h
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (congrArg Subtype.val h : (p : C) = 0)
  have hreg : π ∈ R⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ hp0 (by
    rw [← hπ, h, zero_pow (Fact.out : p.Prime).ne_zero])
  have hdvd : π ^ p ∣ (p : R) := hπ ▸ dvd_rfl
  have hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd) := by
    refine ⟨(TauCeti.frobeniusModPow_injective_iff hdvd).mpr fun y hy ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff (Fact.out : p.Prime).ne_zero).mp hy,
      (TauCeti.frobeniusModPow_surjective_iff hdvd).mpr fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
    exact ⟨y, by rw [hy, sub_self]; exact dvd_zero _⟩
  obtain ⟨ξ, -, hξ, hker⟩ :=
    WittVector.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta hreg hbij
  have hs := WittVector.surjective_fontaineTheta_of_frobeniusModPow_surjective hbij.2
  have hker' := ker_fontaineThetaInvertP_eq_span R p hker
  have hfield := (IsLocalization.algEquiv (Submonoid.powers (p : R))
    (Localization.Away (p : R)) C).toRingEquiv.toMulEquiv.isField (Field.toIsField C)
  let := hfield.toField
  exact ⟨hs, _, isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap
      (Submonoid.powers (p : WittVector p (PreTilt R p)))
      (Localization.Away (p : WittVector p (PreTilt R p))) hξ), hker',
    RingHom.ker_isMaximal_of_surjective _ (surjective_fontaineThetaInvertP R p hs)⟩

/-- The native de Rham plus carrier of an algebraically closed characteristic-zero field
with `p`-adically complete valuation ring is a discrete valuation domain. -/
private theorem bDeRhamPlus_isDiscreteValuationRing :
    ∃ h : IsDomain (BDeRhamPlus R p),
      @IsDiscreteValuationRing (BDeRhamPlus R p) _ h := by
  obtain ⟨-, ξ, hreg, hker, hm⟩ := deRham_data p C R
  exact bDeRhamPlus_dvr_of_regular_generator R p hreg hker hm

/-- The native de Rham plus ring of an algebraically closed characteristic-zero field with
`p`-adically complete valuation ring is a domain. -/
noncomputable instance bDeRhamPlusIsDomain_of_isAlgClosed : IsDomain (BDeRhamPlus R p) :=
  (bDeRhamPlus_isDiscreteValuationRing p C R).choose

/-- The native de Rham plus ring of an algebraically closed characteristic-zero field with
`p`-adically complete valuation ring is a discrete valuation ring. -/
noncomputable instance bDeRhamPlusIsDiscreteValuationRing_of_isAlgClosed :
    IsDiscreteValuationRing (BDeRhamPlus R p) :=
  (bDeRhamPlus_isDiscreteValuationRing p C R).choose_spec

/-- For a `p`-adically complete valuation subring `R` of an algebraically closed
characteristic-zero field `C`, Mathlib's `BDeRham R p` is a fraction field of `BDeRhamPlus R p`. -/
theorem bDeRham_isFractionRing : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) := by
  obtain ⟨-, ξ, -, hker, hm⟩ := deRham_data p C R
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let A := BDeRhamPlus R p
  let t : A := AdicCompletion.of I _ ξ
  let M : Submonoid A := bDeRhamSubmonoid R p
  have hker : I = span {ξ} := hker
  have hmap : I.map (algebraMap _ A) = span {t} := by
    have h := congrArg (Ideal.map (algebraMap _ A)) hker
    rw [map_span, Set.image_singleton] at h
    exact h
  have hfg : I.FG := hker ▸ Submodule.fg_span_singleton ξ
  have hkerMap : RingHom.ker (fontaineThetaBDeRhamPlus R p) =
      I.map (algebraMap _ A) :=
    ker_fontaineThetaBDeRhamPlus_eq_map R p hfg
  have hmax : (span {t}).IsMaximal := by
    rw [← hmap, ← hkerMap]
    exact isMaximal_ker_fontaineThetaBDeRhamPlus R p hfg hm
  have ht0 : t ≠ 0 := fun ht ↦ IsDiscreteValuationRing.not_a_field A
    ((IsLocalRing.eq_maximalIdeal hmax).symm.trans (span_singleton_eq_bot.mpr ht))
  have ht : Irreducible t := ((span_singleton_prime ht0).mp hmax.isPrime).irreducible
  have htM : t ∈ M := Submonoid.subset_closure ⟨ξ, hker, rfl⟩
  have hM : M ≤ nonZeroDivisors A := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hassoc : Associated t (AdicCompletion.of I _ a : A) := by
      have h := congrArg (Ideal.map (algebraMap _ A)) ha
      rw [map_span, Set.image_singleton] at h
      exact span_singleton_eq_span_singleton.mp (hmap.symm.trans h)
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (hassoc.ne_zero_iff.mp ht0)
  have : IsLocalization M (BDeRham R p) := isLocalization_bDeRham R p
  exact (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors A) hM fun a ha ↦ by
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (nonZeroDivisors.ne_zero ha) ht
    exact ⟨t ^ n, pow_mem htM n, hn.dvd⟩).mp inferInstance

/-- The native de Rham localization of an algebraically closed characteristic-zero field
with `p`-adically complete valuation ring is a field. Inverting the kernel generators inverts a
uniformizer of the plus carrier. -/
theorem bDeRham_isField : IsField (BDeRham R p) := by
  have := bDeRham_isFractionRing p C R
  exact (IsFractionRing.toField (BDeRhamPlus R p)).toIsField _

/-- The native de Rham localization of an algebraically closed characteristic-zero field
with `p`-adically complete valuation ring is a domain. -/
theorem bDeRham_isDomain : IsDomain (BDeRham R p) :=
  (bDeRham_isField p C R).isDomain

/-- The native de Rham localization of an algebraically closed characteristic-zero field
with `p`-adically complete valuation ring has characteristic zero. -/
theorem bDeRham_charZero : CharZero (BDeRham R p) :=
  have := bDeRham_isDomain p C R
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] (BDeRham R p)).injective

/-- The native residue map onto the algebraically closed ambient field is surjective. -/
theorem surjective_bDeRhamPlusResidue_of_isAlgClosed :
    Function.Surjective (bDeRhamPlusResidue R p C) :=
  surjective_bDeRhamPlusResidue R p C (deRham_data p C R).1

/-- The maximal ideal of the native de Rham plus ring of an algebraically closed
characteristic-zero field with `p`-adically complete valuation ring is the kernel of Fontaine's
map. -/
theorem maximalIdeal_bDeRhamPlus_of_isAlgClosed :
    IsLocalRing.maximalIdeal (BDeRhamPlus R p) = RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
  rw [← ker_bDeRhamPlusResidue R p C]
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
    (surjective_bDeRhamPlusResidue_of_isAlgClosed p C R))).symm

end AlgebraicallyClosed

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (span {(p : 𝒪[C])}) (𝒪[C])]

local notation "B" => BDeRhamPlus (𝒪[C]) p
local notation "J" => RingHom.ker (fontaineThetaBDeRhamPlus (𝒪[C]) p)

private theorem exists_regular_generator_ker_fontaineThetaInvertP :
    ∃ ξ : Localization.Away (p : WittVector p (PreTilt (𝒪[C]) p)), IsRegular ξ ∧
      RingHom.ker (fontaineThetaInvertP (𝒪[C]) p) = span {ξ} := by
  let h := Huber.isRingOfIntegralElements_integer C
  obtain ⟨ξ, -, hreg, hker⟩ :=
    h.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta (p := p)
  exact ⟨_, isRegular_iff_mem_nonZeroDivisors.mpr (IsLocalization.nonZeroDivisors_le_comap
    (Submonoid.powers (p : WittVector p (PreTilt (𝒪[C]) p))) _ hreg),
    ker_fontaineThetaInvertP_eq_span _ _ hker⟩

variable [CharZero C] in
private theorem deRham_perfectoid_data :
    ∃ ξ : Localization.Away (p : WittVector p (PreTilt (𝒪[C]) p)), IsRegular ξ ∧
      RingHom.ker (fontaineThetaInvertP (𝒪[C]) p) = span {ξ} ∧
      (RingHom.ker (fontaineThetaInvertP (𝒪[C]) p)).IsMaximal := by
  obtain ⟨ξ, hreg, hker⟩ := exists_regular_generator_ker_fontaineThetaInvertP (p := p) (C := C)
  let h := Huber.isRingOfIntegralElements_integer C
  let := h.isIntegralPerfectoid (p := p)
  have hs := surjective_fontaineThetaInvertP (𝒪[C]) p
    (IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := 𝒪[C]))
  have hp : (p : 𝒪[C]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have : IsLocalization.Away (p : 𝒪[C]) C :=
    PreValuationRing.isLocalization_away_of_isFractionRing hp C
  have hfield := (IsLocalization.algEquiv (Submonoid.powers (p : 𝒪[C]))
    (Localization.Away (p : 𝒪[C])) C).toRingEquiv.toMulEquiv.isField (Field.toIsField C)
  let := hfield.toField
  exact ⟨ξ, hreg, hker, RingHom.ker_isMaximal_of_surjective _ hs⟩

variable [CharZero C] in
private theorem bDeRhamPlus_dvr_of_perfectoid :
    ∃ h : IsDomain B, @IsDiscreteValuationRing B _ h := by
  obtain ⟨ξ, hreg, hker, hm⟩ := deRham_perfectoid_data (p := p) (C := C)
  exact bDeRhamPlus_dvr_of_regular_generator (𝒪[C]) p hreg hker hm

/-- The native de Rham plus ring over a characteristic-zero perfectoid field is a domain. -/
noncomputable instance bDeRhamPlusIsDomain [CharZero C] : IsDomain B :=
  (bDeRhamPlus_dvr_of_perfectoid (p := p) (C := C)).choose

/-- The native de Rham plus ring over a characteristic-zero perfectoid field
is a discrete valuation ring. -/
noncomputable instance bDeRhamPlusIsDiscreteValuationRing [CharZero C] :
    IsDiscreteValuationRing B :=
  (bDeRhamPlus_dvr_of_perfectoid (p := p) (C := C)).choose_spec

/-- Over a characteristic-zero perfectoid field, the maximal ideal of the native
de Rham plus ring is Fontaine's kernel. -/
theorem maximalIdeal_bDeRhamPlus_integer [CharZero C] :
    IsLocalRing.maximalIdeal B = J := by
  obtain ⟨ξ, -, hker, hm⟩ := deRham_perfectoid_data (p := p) (C := C)
  exact maximalIdeal_bDeRhamPlus _ _ (hker ▸ Submodule.fg_span_singleton ξ) hm

/-- The native plus carrier over a complete perfectoid field is complete for its
Fontaine kernel. -/
noncomputable instance bDeRhamPlusIsAdicComplete : IsAdicComplete J B := by
  obtain ⟨ξ, -, hker⟩ := exists_regular_generator_ker_fontaineThetaInvertP (p := p) (C := C)
  exact isAdicComplete_bDeRhamPlus_of_fg _ _ (hker ▸ Submodule.fg_span_singleton ξ)

end PerfectoidField

end TauCeti
