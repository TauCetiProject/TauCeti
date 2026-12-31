/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.CoefficientExtension

import Mathlib.RingTheory.RingHom.Finite
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Etale.Lifting
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# Independence of the completed local period ring of the coefficient ring

Let `O → O'` be an integral extension of local rings with maximal ideals `(π)` and `(π')` generated
by nonzerodivisors and with finite residue fields, for instance the rings of integers of a finite
extension of nonarchimedean local fields, and let `R` be an `O'`-algebra as in the construction of
Fontaine's map for `O` and for `O'`. The ring `B_dR⁺` of the untilt `R` can be built from
`W_π(R^(♭,Q))[1/π]` or from `W_π'(R^(♭,Q'))[1/π']`. The extension of coefficients
`TauCeti.RamifiedWittVector.coefficientMap` induces a map from the first ring to the second
(`TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap`), compatible with Fontaine's maps to
`R[1/π] = R[1/π']`, natural in `R` and transitive in `O'`.

If `O` is complete, `O'` is finite over `O`, `O'[1/π']` is formally étale over `O`, and Fontaine's
map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective, then this map is an isomorphism
(`TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientEquiv`). Indeed the map
`W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']` is formally étale and an isomorphism modulo the ideals of
the untilt, both quotients being `R[1/π]`; hence it is an isomorphism modulo all powers of these
ideals (`TauCeti.RamifiedWittVector.quotientMap_pow_coefficientMapAway_bijective`). As this map is
also finite, the isomorphism respects the filtrations by powers of the ideal of the untilt, so it
extends to the period rings `B_dR` (`TauCeti.RamifiedWittVector.bDeRhamCoefficientEquiv`). The
ideals of the untilt need not be finitely generated before completion. For integral perfectoid `R`,
Fontaine's map is surjective by `TauCeti.RamifiedWittVector.surjective_fontaineThetaAway` and
`TauCeti.RamifiedWittVector.surjective_fontaineTheta_of_isIntegralPerfectoid`.

The hypothesis that `O'[1/π']` is formally étale over `O` holds for finite separable extensions of
local fields, see
`TauCeti.IsDiscreteValuationRing.formallyEtale_localizationAway_of_isSeparable`. It cannot be
dropped: for `O = 𝔽_q⟦t⟧` and `O' = 𝔽_q⟦t^(1/p)⟧`, the map sends a generator of the ideal of the
untilt to a unit times the `p`-th power of a generator.

## Main definitions

* `TauCeti.RamifiedWittVector.coefficientMapAway`: the map
  `W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']`.
* `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientEquiv`: the map of completed local period rings,
  and the isomorphism that it is under the hypotheses above.
* `TauCeti.RamifiedWittVector.bDeRhamCoefficientEquiv`: the isomorphism of the rings `B_dR`.

## Main results

* `TauCeti.RamifiedWittVector.fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap`: compatibility
  with Fontaine's maps.
* `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bDeRhamPlusMap`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_self`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientMap`: naturality, the
  case of unchanged coefficients, and transitivity.
* `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bijective`: the map is bijective under
  the same hypotheses.
* `TauCeti.RamifiedWittVector.quotientMap_pow_coefficientMapAway_bijective`: so are the maps of
  finite thickenings of the untilt.
* `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`: it carries the ideal
  of the untilt onto the ideal of the untilt, under the same hypotheses.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1 and §2.
-/

public section

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing Polynomial Perfectoid TwistedPreTilt

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] (π : O)
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  [CommRing O'] [IsLocalRing O'] [Finite (ResidueField O')] (π' : O')
  [Fact (maximalIdeal O' = Ideal.span {π'})] [Fact (π' ∈ nonZeroDivisors O')]
  [Algebra O O']
  (R : Type*) [CommRing R] [Algebra O R] [Algebra O' R] [IsScalarTower O O' R]
  (p f f' : ℕ) [Fact p.Prime]
  [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (Nat.card (ResidueField O') = p ^ f')]
  [Fact (f ≠ 0)] [Fact (f' ≠ 0)]
  [CharP (R ⧸ Ideal.span {algebraMap O R π}) p] [IsAdicComplete (Ideal.span {algebraMap O R π}) R]
  [CharP (R ⧸ Ideal.span {algebraMap O' R π'}) p]
  [IsAdicComplete (Ideal.span {algebraMap O' R π'}) R]
  (Q : O[X]) [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]
  (Q' : O'[X])
  [Fact (Q'.map (Ideal.Quotient.mk (Ideal.span {π'})) = X ^ Nat.card (ResidueField O'))]

local notation "W" => RamifiedWittVector π
  (TwistedPreTilt (Ideal.span {algebraMap O R π}) p f (Q.map (algebraMap O R)))
local notation "W'" => RamifiedWittVector π'
  (TwistedPreTilt (Ideal.span {algebraMap O' R π'}) p f' (Q'.map (algebraMap O' R)))
local notation "L" => Localization.Away (algebraMap O W π)
local notation "L'" => Localization.Away (algebraMap O' W' π')
local notation "B⁺" => BDeRhamPlus π R p f Q
local notation "B'⁺" => BDeRhamPlus π' R p f' Q'

-- `RingHom.toIntAlgHom` uses this `ℤ`-algebra structure. Localizations also inherit one from the
-- localized ring, which is not definitionally equal to it.
attribute [local instance high] Ring.toIntAlgebra

omit [Finite (ResidueField O)] [Finite (ResidueField O')] [Fact (π ∈ nonZeroDivisors O)]
  [Fact (π' ∈ nonZeroDivisors O')] [CharP (R ⧸ Ideal.span {algebraMap O R π}) p]
  [IsAdicComplete (Ideal.span {algebraMap O R π}) R]
  [CharP (R ⧸ Ideal.span {algebraMap O' R π'}) p]
  [IsAdicComplete (Ideal.span {algebraMap O' R π'}) R] in
/-- The ring `R[1/π]` is also the localization of `R` away from `π'`. -/
local instance isLocalization_away_localizationAway [Algebra.IsIntegral O O'] :
    IsLocalization.Away (algebraMap O' R π') (Localization.Away (algebraMap O R π)) :=
  (IsLocalRing.isLocalization_away_algebraMap_iff (π := π) (ϖ := π') Fact.out Fact.out _).1
    inferInstance

section Integral

variable [Algebra.IsIntegral O O']

/-- The ring `W_π'(R^(♭,Q'))[1/π']` is also the localization of `W_π'(R^(♭,Q'))` away from the image
of `π`. -/
local instance isLocalization_away_coefficientMap :
    IsLocalization.Away (coefficientMap (algebraMap O W π) : W') L' := by
  let : Algebra O W' := .compHom W' (algebraMap O O')
  have : IsScalarTower O O' W' := .of_algebraMap_eq fun _ ↦ rfl
  rw [coefficientMap_algebraMap, ← IsScalarTower.algebraMap_apply O O' W']
  exact (IsLocalRing.isLocalization_away_algebraMap_iff (π := π) (ϖ := π') Fact.out Fact.out L').2
    inferInstance

/-- The extension of coefficients `W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']`. -/
noncomputable def coefficientMapAway : L →+* L' :=
  IsLocalization.Away.map L L' (coefficientMap : W →+* W') (algebraMap O W π)

/-- `coefficientMapAway` extends `coefficientMap`. -/
@[simp]
theorem coefficientMapAway_algebraMap (x : W) :
    coefficientMapAway π π' R p f f' Q Q' (algebraMap W L x) =
      algebraMap W' L' (coefficientMap x) := by
  simp [coefficientMapAway, IsLocalization.Away.map]

/-- Without a change of the coefficients, the uniformizer or the polynomial, `coefficientMapAway` is
the identity. -/
@[simp]
theorem coefficientMapAway_self (x : L) : coefficientMapAway π π R p f f Q Q x = x := by
  have key : coefficientMapAway π π R p f f Q Q = .id L :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W π)) <| RingHom.ext fun y ↦ by simp
  exact congr($key x)

/-- The extension of coefficients is finite after inverting the uniformizers too. -/
theorem finite_coefficientMapAway : (coefficientMapAway π π' R p f f' Q Q').Finite :=
  RingHom.localization_away_map_finite W W' L L' coefficientMap (algebraMap O W π)
    finite_coefficientMap

section Theta

variable (C : Type*) [CommRing C] [Algebra O C] [Algebra O' C] [Algebra R C] [IsScalarTower O R C]
  [IsScalarTower O' R C] [IsLocalization.Away (algebraMap O' R π') C]

/-- `coefficientMapAway` intertwines Fontaine's maps to `R[1/π] = R[1/π']`. A localization of `R`
away from `π'` is one away from `π`, by `TauCeti.IsLocalRing.isLocalization_away_algebraMap_iff`. -/
@[simp]
theorem fontaineThetaAway_coefficientMapAway (x : L) :
    fontaineThetaAway π' R p f' Q' C (coefficientMapAway π π' R p f f' Q Q' x) =
      haveI := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
        Fact.out Fact.out C).2 inferInstance
      fontaineThetaAway π R p f Q C x := by
  have := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
    Fact.out Fact.out C).2 inferInstance
  have key : (fontaineThetaAway π' R p f' Q' C : L' →+* C).comp
      (coefficientMapAway π π' R p f f' Q Q') = (fontaineThetaAway π R p f Q C : L →+* C) :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W π)) <| RingHom.ext fun y ↦ by simp
  exact congr($key x)

end Theta

/-- The ideal of the untilt `R` over `O` is the preimage of the ideal of the untilt over `O'`. -/
@[simp]
theorem comap_untiltIdeal_coefficientMapAway :
    (untiltIdeal π' R p f' Q').comap (coefficientMapAway π π' R p f f' Q Q') =
      untiltIdeal π R p f Q := by
  let C := Localization.Away (algebraMap O R π)
  ext x
  rw [Ideal.mem_comap, mem_untiltIdeal_iff π' R p f' Q' C, mem_untiltIdeal_iff π R p f Q C,
    fontaineThetaAway_coefficientMapAway]

/-- **Modulo the ideals of the untilt, the extension of coefficients is an isomorphism** if
Fontaine's map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective: both quotients are then `R[1/π]`. -/
theorem quotientMap_coefficientMapAway_bijective
    (hθ : Function.Surjective
      (fontaineThetaAway π R p f Q (Localization.Away (algebraMap O R π)))) :
    Function.Bijective (Ideal.quotientMap _ (coefficientMapAway π π' R p f f' Q Q')
      (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge) := by
  let C := Localization.Away (algebraMap O R π)
  refine ⟨Ideal.quotientMap_injective' (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').le,
    fun y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := hθ (fontaineThetaAway π' R p f' Q' C y)
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, mem_untiltIdeal_iff π' R p f' Q' C, map_sub, ← hx,
    sub_eq_zero]
  exact fontaineThetaAway_coefficientMapAway π π' R p f f' Q Q' C x

/-- The ideal of the untilt over `O` is carried into the one over `O'`, stated for
`coefficientMapAway` as a homomorphism of `ℤ`-algebras, to which `AdicCompletion.mapₐ` applies. -/
private theorem untiltIdeal_le_comap_toIntAlgHom :
    untiltIdeal π R p f Q ≤
      (untiltIdeal π' R p f' Q').comap (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom :=
  fun x hx ↦ by
    rwa [Ideal.mem_comap, RingHom.coe_coe, RingHom.toIntAlgHom_apply, ← Ideal.mem_comap,
      comap_untiltIdeal_coefficientMapAway]

/-- **Extension of coefficients for `B_dR⁺`**: the map from the completed local period ring of `R`
over `O` to the one over `O'` induced by `coefficientMapAway`. -/
noncomputable def bDeRhamPlusCoefficientMap : B⁺ →+* B'⁺ :=
  (AdicCompletion.mapₐ (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom
    (untiltIdeal_le_comap_toIntAlgHom π π' R p f f' Q Q')).toRingHom

/-- The defining formula of `bDeRhamPlusCoefficientMap`. It serves the proofs in this file; the
choice of the base ring `ℤ` is immaterial by `bDeRhamPlusCoefficientMap_eq_mapₐ`. -/
private theorem bDeRhamPlusCoefficientMap_apply (x : B⁺) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x =
      AdicCompletion.mapₐ (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom
        (untiltIdeal_le_comap_toIntAlgHom π π' R p f f' Q Q') x := by
  rw [bDeRhamPlusCoefficientMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- `bDeRhamPlusCoefficientMap` is the map of completions `AdicCompletion.mapₐ` of every algebra
homomorphism, over any base ring, with the values of `coefficientMapAway`. -/
theorem bDeRhamPlusCoefficientMap_eq_mapₐ {k : Type*} [CommRing k] [Algebra k L] [Algebra k L']
    (g : L →ₐ[k] L') (hg : ∀ y, g y = coefficientMapAway π π' R p f f' Q Q' y)
    (hI : untiltIdeal π R p f Q ≤ (untiltIdeal π' R p f' Q').comap g) (x : B⁺) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x = AdicCompletion.mapₐ g hI x := by
  rw [bDeRhamPlusCoefficientMap_apply]
  exact AdicCompletion.mapₐ_congr (fun y ↦ (RingHom.toIntAlgHom_apply _ y).trans (hg y).symm) x

/-- Modulo the `n`-th powers of the ideals of the untilt, `bDeRhamPlusCoefficientMap` is the map
induced by `coefficientMapAway`. -/
@[simp]
theorem evalₐ_bDeRhamPlusCoefficientMap (n : ℕ) (x : B⁺) :
    AdicCompletion.evalₐ (untiltIdeal π' R p f' Q') n
        (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      Ideal.quotientMap _ (coefficientMapAway π π' R p f f' Q Q')
        (Ideal.pow_le_comap_pow_of_le_comap (coefficientMapAway π π' R p f f' Q Q')
          (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge n)
        (AdicCompletion.evalₐ (untiltIdeal π R p f Q) n x) := by
  rw [bDeRhamPlusCoefficientMap_apply, AdicCompletion.evalₐ_mapₐ]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom_toRingHom]

/-- Modulo the ideals of the untilt, `bDeRhamPlusCoefficientMap` is the map induced by
`coefficientMapAway`. -/
@[simp]
theorem evalOneₐ_bDeRhamPlusCoefficientMap (x : B⁺) :
    AdicCompletion.evalOneₐ (untiltIdeal π' R p f' Q')
        (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      Ideal.quotientMap _ (coefficientMapAway π π' R p f f' Q Q')
        (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge
        (AdicCompletion.evalOneₐ (untiltIdeal π R p f Q) x) := by
  rw [bDeRhamPlusCoefficientMap_apply, AdicCompletion.evalOneₐ_mapₐ]
  simp only [RingHom.toIntAlgHom_toRingHom]

/-- `bDeRhamPlusCoefficientMap` extends `coefficientMapAway`. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_algebraMap_away (x : L) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' (algebraMap L B⁺ x) =
      algebraMap L' B'⁺ (coefficientMapAway π π' R p f f' Q Q' x) := by
  rw [bDeRhamPlusCoefficientMap_apply]
  exact (AdicCompletion.mapₐ_of _ _ x).trans (congrArg _ (RingHom.toIntAlgHom_apply _ x))

/-- Without a change of the coefficients, the uniformizer or the polynomial,
`bDeRhamPlusCoefficientMap` is the identity. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_self (x : B⁺) :
    bDeRhamPlusCoefficientMap π π R p f f Q Q x = x := by
  rw [bDeRhamPlusCoefficientMap_eq_mapₐ π π R p f f Q Q (AlgHom.id L L)
    (fun y ↦ (coefficientMapAway_self π R p f Q y).symm) (fun y hy ↦ by simpa using hy),
    AdicCompletion.mapₐ_id, AlgHom.id_apply]

/-- `bDeRhamPlusCoefficientMap` extends `coefficientMap`. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_algebraMap (x : W) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' (algebraMap W B⁺ x) =
      algebraMap W' B'⁺ (coefficientMap x) := by
  rw [IsScalarTower.algebraMap_apply W L, bDeRhamPlusCoefficientMap_algebraMap_away,
    coefficientMapAway_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- `bDeRhamPlusCoefficientMap` extends `O → O'`. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_algebraMap_coefficients (a : O) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' (algebraMap O B⁺ a) =
      algebraMap O' B'⁺ (algebraMap O O' a) := by
  rw [IsScalarTower.algebraMap_apply O W B⁺, bDeRhamPlusCoefficientMap_algebraMap,
    coefficientMap_algebraMap, ← IsScalarTower.algebraMap_apply O' W' B'⁺]

/-- **`bDeRhamPlusCoefficientMap` intertwines Fontaine's maps** to `R[1/π] = R[1/π']`. A
localization of `R` away from `π'` is one away from `π`, by
`TauCeti.IsLocalRing.isLocalization_away_algebraMap_iff`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap (C : Type*) [CommRing C] [Algebra O C]
    [Algebra O' C] [Algebra R C] [IsScalarTower O R C] [IsScalarTower O' R C]
    [IsLocalization.Away (algebraMap O' R π') C] (x : B⁺) :
    fontaineThetaBDeRhamPlus π' R p f' Q' C (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      haveI := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
        Fact.out Fact.out C).2 inferInstance
      fontaineThetaBDeRhamPlus π R p f Q C x := by
  have := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
    Fact.out Fact.out C).2 inferInstance
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (untiltIdeal π R p f Q) x)
  rw [fontaineThetaBDeRhamPlus_eq_of_evalOneₐ π R p f Q C hy.symm,
    ← fontaineThetaAway_coefficientMapAway π π' R p f f' Q Q']
  refine fontaineThetaBDeRhamPlus_eq_of_evalOneₐ π' R p f' Q' C ?_
  rw [evalOneₐ_bDeRhamPlusCoefficientMap, ← hy, Ideal.quotientMap_mk]

section Naturality

variable {R} {S : Type*} [CommRing S] [Algebra O S] [Algebra O' S] [IsScalarTower O O' S]
  [CharP (S ⧸ Ideal.span {algebraMap O S π}) p] [IsAdicComplete (Ideal.span {algebraMap O S π}) S]
  [CharP (S ⧸ Ideal.span {algebraMap O' S π'}) p]
  [IsAdicComplete (Ideal.span {algebraMap O' S π'}) S]
  (P : O[X]) [Fact (P.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]
  (P' : O'[X])
  [Fact (P'.map (Ideal.Quotient.mk (Ideal.span {π'})) = X ^ Nat.card (ResidueField O'))]

/-- `coefficientMapAway` commutes with the maps induced by an `O'`-algebra map `g : R → S`. -/
theorem coefficientMapAway_mapAway (g : R →ₐ[O'] S) (x : L) :
    coefficientMapAway π π' S p f f' P P' (mapAway π p f Q P (g.restrictScalars O) x) =
      mapAway π' p f' Q' P' g (coefficientMapAway π π' R p f f' Q Q' x) := by
  have key : (coefficientMapAway π π' S p f f' P P').comp
      (mapAway π p f Q P (g.restrictScalars O)).toRingHom =
      (mapAway π' p f' Q' P' g).toRingHom.comp (coefficientMapAway π π' R p f f' Q Q') :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W π)) <| RingHom.ext fun y ↦ by
      simpa using congrArg (algebraMap _ (Localization.Away _))
        (coefficientMap_map_mapOfResidueField y g)
  exact congr($key x)

/-- **Naturality in `R`.** `bDeRhamPlusCoefficientMap` commutes with the maps induced by an
`O'`-algebra map `g : R → S`. -/
theorem bDeRhamPlusCoefficientMap_bDeRhamPlusMap (g : R →ₐ[O'] S) (x : B⁺) :
    bDeRhamPlusCoefficientMap π π' S p f f' P P'
        (bDeRhamPlusMap π p f Q P (g.restrictScalars O) x) =
      bDeRhamPlusMap π' p f' Q' P' g (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) := by
  -- `AdicCompletion.mapₐ_comm` is about algebras over one ring, here `ℤ`.
  let σ := (mapAway π p f Q P (g.restrictScalars O)).toRingHom.toIntAlgHom
  let τ := (mapAway π' p f' Q' P' g).toRingHom.toIntAlgHom
  have hσ (y : L) : σ y = mapAway π p f Q P (g.restrictScalars O) y := RingHom.toIntAlgHom_apply _ y
  have hτ (y : L') : τ y = mapAway π' p f' Q' P' g y := RingHom.toIntAlgHom_apply _ y
  have hσI : untiltIdeal π R p f Q ≤ (untiltIdeal π S p f P).comap σ := fun y hy ↦ by
    rw [Ideal.mem_comap, RingHom.coe_coe, hσ]
    exact Ideal.mem_comap.1 (untiltIdeal_le_comap_mapAway π p f Q P _ hy)
  have hτI : untiltIdeal π' R p f' Q' ≤ (untiltIdeal π' S p f' P').comap τ := fun y hy ↦ by
    rw [Ideal.mem_comap, RingHom.coe_coe, hτ]
    exact Ideal.mem_comap.1 (untiltIdeal_le_comap_mapAway π' p f' Q' P' g hy)
  rw [bDeRhamPlusMap_def, bDeRhamPlusMap_def,
    AdicCompletion.mapₐ_congr (f₂ := σ) (hf₂ := hσI) (fun y ↦ (hσ y).symm) x,
    AdicCompletion.mapₐ_congr (f₂ := τ) (hf₂ := hτI) (fun y ↦ (hτ y).symm),
    bDeRhamPlusCoefficientMap_apply, bDeRhamPlusCoefficientMap_apply]
  refine AdicCompletion.mapₐ_comm _ _ _ _ σ _ τ _ (fun y ↦ ?_) x
  rw [hτ, hσ, RingHom.toIntAlgHom_apply, RingHom.toIntAlgHom_apply]
  exact (coefficientMapAway_mapAway π π' p f f' Q Q' P P' g y).symm

end Naturality

section Transitivity

variable {O'' : Type*} [CommRing O''] [IsLocalRing O''] [Finite (ResidueField O'')] (π'' : O'')
  [Fact (maximalIdeal O'' = Ideal.span {π''})] [Fact (π'' ∈ nonZeroDivisors O'')] [Algebra O O'']
  [Algebra O' O''] [IsScalarTower O O' O''] [Algebra.IsIntegral O' O''] [Algebra O'' R]
  [IsScalarTower O' O'' R] (f'' : ℕ)
  [Fact (Nat.card (ResidueField O'') = p ^ f'')] [Fact (f'' ≠ 0)]
  [CharP (R ⧸ Ideal.span {algebraMap O'' R π''}) p]
  [IsAdicComplete (Ideal.span {algebraMap O'' R π''}) R] (Q'' : O''[X])
  [Fact (Q''.map (Ideal.Quotient.mk (Ideal.span {π''})) = X ^ Nat.card (ResidueField O''))]

/-- `coefficientMapAway` is transitive in towers `O → O' → O''`. -/
@[simp]
theorem coefficientMapAway_coefficientMapAway (x : L) :
    coefficientMapAway π' π'' R p f' f'' Q' Q'' (coefficientMapAway π π' R p f f' Q Q' x) =
      haveI : Algebra.IsIntegral O O'' := .trans O'
      haveI : IsScalarTower O O'' R := .to₁₃₄ O O' O'' R
      coefficientMapAway π π'' R p f f'' Q Q'' x := by
  have : Algebra.IsIntegral O O'' := .trans O'
  have : IsScalarTower O O'' R := .to₁₃₄ O O' O'' R
  have key : (coefficientMapAway π' π'' R p f' f'' Q' Q'').comp
      (coefficientMapAway π π' R p f f' Q Q') = coefficientMapAway π π'' R p f f'' Q Q'' :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W π)) <| RingHom.ext fun y ↦ by simp
  exact congr($key x)

/-- **Transitivity.** For a tower `O → O' → O''`, extending the coefficients of `B_dR⁺` twice is
extending them once. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientMap (x : B⁺) :
    bDeRhamPlusCoefficientMap π' π'' R p f' f'' Q' Q''
        (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      haveI : Algebra.IsIntegral O O'' := .trans O'
      haveI : IsScalarTower O O'' R := .to₁₃₄ O O' O'' R
      bDeRhamPlusCoefficientMap π π'' R p f f'' Q Q'' x := by
  have : Algebra.IsIntegral O O'' := .trans O'
  have : IsScalarTower O O'' R := .to₁₃₄ O O' O'' R
  rw [bDeRhamPlusCoefficientMap_apply, bDeRhamPlusCoefficientMap_apply, AdicCompletion.mapₐ_mapₐ]
  refine (bDeRhamPlusCoefficientMap_eq_mapₐ π π'' R p f f'' Q Q'' _ (fun y ↦ ?_) _ x).symm
  rw [AlgHom.comp_apply, RingHom.toIntAlgHom_apply, RingHom.toIntAlgHom_apply,
    coefficientMapAway_coefficientMapAway]

end Transitivity

/-- The ideal of the untilt in `B_dR⁺` over `O` is carried into the one over `O'`. -/
theorem map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_le :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') ≤
      bDeRhamPlusIdeal π' R p f' Q' := by
  rw [bDeRhamPlusIdeal_def, bDeRhamPlusIdeal_def, Ideal.map_le_iff_le_comap]
  exact Ideal.map_le_comap_of_apply_algebraMap _
    (Ideal.map_le_iff_le_comap.2 (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge) _
      (bDeRhamPlusCoefficientMap_algebraMap_away π π' R p f f' Q Q')

/-- The ideal of the untilt in `B_dR⁺` over `O` is the preimage of the one over `O'`, if the ideal
of the untilt over `O` is finitely generated before completion. For `R` integral perfectoid this
holds by `fg_untiltIdeal`, see `comap_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`. -/
theorem comap_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg (h : (untiltIdeal π R p f Q).FG) :
    (bDeRhamPlusIdeal π' R p f' Q').comap (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamPlusIdeal π R p f Q := by
  let C := Localization.Away (algebraMap O R π)
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.1
    (map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_le π π' R p f f' Q Q'))
  -- Fontaine's map over `O'` kills the image of `x`, so the one over `O` kills `x`.
  rw [mem_bDeRhamPlusIdeal_iff_of_fg π R p f Q C h,
    ← fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap π π' R p f f' Q Q' C]
  exact bDeRhamPlusIdeal_le_ker_fontaineThetaBDeRhamPlus π' R p f' Q' C hx

/-- For `R` integral perfectoid, the ideal of the untilt in `B_dR⁺` over `O` is the preimage of the
one over `O'`. -/
@[simp]
theorem comap_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap [IsIntegralPerfectoid p R] :
    (bDeRhamPlusIdeal π' R p f' Q').comap (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamPlusIdeal π R p f Q :=
  comap_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q'
    (fg_untiltIdeal π R p f Q)

end Integral

section Etale

variable [Module.Finite O O'] [IsAdicComplete (Ideal.span {π}) O]
  [Algebra.FormallyEtale O (Localization.Away π')]

/-- `W_π'(R^(♭,Q'))[1/π']` as an algebra along `coefficientMapAway`. This is only used to apply the
lemmas about formally étale algebras. -/
private noncomputable abbrev coefficientAwayAlgebra : Algebra L L' :=
  (coefficientMapAway π π' R p f f' Q Q').toAlgebra

/-- If `O` is `π`-adically complete, `O'` is finite over `O` and `O'[1/π']` is formally étale over
`O`, then `W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']` is formally étale. -/
theorem formallyEtale_coefficientMapAway :
    (coefficientMapAway π π' R p f f' Q Q').FormallyEtale := by
  let := coefficientAwayAlgebra π π' R p f f' Q Q'
  let : Algebra W L' := ((algebraMap W' L').comp coefficientMap).toAlgebra
  have : IsScalarTower W L L' := .of_algebraMap_eq fun x ↦
    (coefficientMapAway_algebraMap π π' R p f f' Q Q' x).symm
  have : Algebra.FormallyEtale W L' :=
    formallyEtale_algebraMap_comp_coefficientMap (Localization.Away π') L'
  exact Algebra.FormallyEtale.localization_base (.powers (algebraMap O W π)) (Rₘ := L)

/-- **The finite thickenings of the untilt do not depend on the coefficient ring**: modulo the
`n`-th powers of the ideals of the untilt, `W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']` is an
isomorphism for every `n`, under the hypotheses of `bDeRhamPlusCoefficientMap_bijective`. -/
theorem quotientMap_pow_coefficientMapAway_bijective
    (hθ : Function.Surjective
      (fontaineThetaAway π R p f Q (Localization.Away (algebraMap O R π)))) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (untiltIdeal π' R p f' Q' ^ n)
      (coefficientMapAway π π' R p f f' Q Q')
      (Ideal.pow_le_comap_pow_of_le_comap (coefficientMapAway π π' R p f f' Q Q')
        (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge n)) :=
  letI := coefficientAwayAlgebra π π' R p f f' Q Q'
  haveI : Algebra.FormallyEtale L L' := formallyEtale_coefficientMapAway π π' R p f f' Q Q'
  Algebra.FormallyEtale.quotientMap_pow_bijective
    (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge
    (quotientMap_coefficientMapAway_bijective π π' R p f f' Q Q' hθ) n

/-- **The extension of coefficients of `B_dR⁺` is bijective** if `O` is `π`-adically complete, `O'`
is finite over `O`, `O'[1/π']` is formally étale over `O` and Fontaine's map
`W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective. The last condition holds if Fontaine's map
`W_π(R^(♭,Q)) → R` is surjective, by `surjective_fontaineThetaAway`. -/
theorem bDeRhamPlusCoefficientMap_bijective
    (hθ : Function.Surjective
      (fontaineThetaAway π R p f Q (Localization.Away (algebraMap O R π)))) :
    Function.Bijective (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') := by
  rw [funext (bDeRhamPlusCoefficientMap_apply π π' R p f f' Q Q')]
  refine AdicCompletion.mapₐ_bijective _ _ fun n ↦ ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toIntAlgHom_toRingHom]
  exact quotientMap_pow_coefficientMapAway_bijective π π' R p f f' Q Q' hθ n

section Surjective

variable (hθ : Function.Surjective
  (fontaineThetaAway π R p f Q (Localization.Away (algebraMap O R π))))

/-- **`B_dR⁺` does not depend on the coefficient ring**: if `O` is `π`-adically complete, `O'` is
finite over `O`, `O'[1/π']` is formally étale over `O` and Fontaine's map
`W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective, `bDeRhamPlusCoefficientMap` is an isomorphism. -/
noncomputable def bDeRhamPlusCoefficientEquiv : B⁺ ≃+* B'⁺ :=
  .ofBijective _ (bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ)

/-- The isomorphism `bDeRhamPlusCoefficientEquiv` is `bDeRhamPlusCoefficientMap`. -/
@[simp]
theorem bDeRhamPlusCoefficientEquiv_apply (x : B⁺) :
    bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ x =
      bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x :=
  (rfl)

/-- The inverse of `bDeRhamPlusCoefficientEquiv` cancels `bDeRhamPlusCoefficientMap`. -/
@[simp]
theorem bDeRhamPlusCoefficientEquiv_symm_bDeRhamPlusCoefficientMap (x : B⁺) :
    (bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm
      (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) = x :=
  (bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm_apply_apply x

/-- `bDeRhamPlusCoefficientMap` cancels the inverse of `bDeRhamPlusCoefficientEquiv`. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientEquiv_symm (x : B'⁺) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q'
      ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm x) = x :=
  (bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).apply_symm_apply x

/-- The inverse of `bDeRhamPlusCoefficientEquiv` is compatible with Fontaine's maps. A localization
of `R` away from `π` is one away from `π'`, by
`TauCeti.IsLocalRing.isLocalization_away_algebraMap_iff`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientEquiv_symm
    (C : Type*) [CommRing C] [Algebra O C] [Algebra O' C] [Algebra R C] [IsScalarTower O R C]
    [IsScalarTower O' R C] [IsLocalization.Away (algebraMap O R π) C] (x : B'⁺) :
    fontaineThetaBDeRhamPlus π R p f Q C
        ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm x) =
      haveI := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
        Fact.out Fact.out C).1 inferInstance
      fontaineThetaBDeRhamPlus π' R p f' Q' C x := by
  have := (IsLocalRing.isLocalization_away_algebraMap_iff (A := R) (π := π) (ϖ := π')
    Fact.out Fact.out C).1 inferInstance
  rw [← fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap π π' R p f f' Q Q' C,
    bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientEquiv_symm]

include hθ

/-- **The filtration of `B_dR⁺` does not depend on the coefficient ring**: the ideal of the untilt
over `O` generates the one over `O'`, under the hypotheses of `bDeRhamPlusCoefficientEquiv` (`O` is
`π`-adically complete, `O'` is finite over `O`, `O'[1/π']` is formally étale over `O` and Fontaine's
map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective). The ideals need not be finitely generated before
completion. -/
theorem map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamPlusIdeal π' R p f' Q' := by
  let := coefficientAwayAlgebra π π' R p f f' Q Q'
  have : Algebra.FormallyEtale L L' := formallyEtale_coefficientMapAway π π' R p f f' Q Q'
  have : Module.Finite L L' := finite_coefficientMapAway π π' R p f f' Q Q'
  rw [bDeRhamPlusIdeal_def, bDeRhamPlusIdeal_def, Ideal.map_map,
    ← Algebra.FormallyUnramified.map_algebraMap_adicCompletion_eq
      (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge
      (quotientMap_coefficientMapAway_bijective π π' R p f f' Q Q' hθ),
    IsScalarTower.algebraMap_eq L L' B'⁺]
  exact congrArg (Ideal.map · _)
    (RingHom.ext (bDeRhamPlusCoefficientMap_algebraMap_away π π' R p f f' Q Q'))

/-- An element generates the ideal of the untilt over `O` exactly when its image generates the one
over `O'`, under the hypotheses of `map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`. -/
theorem bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff {t : B⁺} :
    bDeRhamPlusIdeal π' R p f' Q' =
        Ideal.span {bDeRhamPlusCoefficientMap π π' R p f f' Q Q' t} ↔
      bDeRhamPlusIdeal π R p f Q = Ideal.span {t} := by
  have hspan : (Ideal.span {t}).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      Ideal.span {bDeRhamPlusCoefficientMap π π' R p f f' Q Q' t} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap π π' R p f f' Q Q' hθ, ← hspan]
  exact (Ideal.relIsoOfBijective _
    (bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ)).symm.injective.eq_iff

/-- The elements inverted in `B_dR` over `O` correspond to those inverted in `B_dR` over `O'`, under
the hypotheses of `map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`. -/
theorem map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap :
    (bDeRhamSubmonoid π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamSubmonoid π' R p f' Q' := by
  have hb := bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ
  rw [bDeRhamSubmonoid_def, bDeRhamSubmonoid_def, MonoidHom.map_mclosure]
  refine congrArg _ (Set.ext fun t ↦ ?_)
  obtain ⟨t, rfl⟩ := hb.2 t
  exact hb.1.mem_set_image.trans
    (bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff π π' R p f f' Q Q' hθ).symm

/-- **`B_dR` does not depend on the coefficient ring**: the isomorphism of the rings `B_dR` of `R`
over `O` and over `O'` that extends `bDeRhamPlusCoefficientEquiv`, under the hypotheses of the
latter (`O` is `π`-adically complete, `O'` is finite over `O`, `O'[1/π']` is formally étale over `O`
and Fontaine's map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective). -/
noncomputable def bDeRhamCoefficientEquiv : BDeRham π R p f Q ≃+* BDeRham π' R p f' Q' :=
  IsLocalization.ringEquivOfRingEquiv (M := bDeRhamSubmonoid π R p f Q)
    (T := bDeRhamSubmonoid π' R p f' Q') _ _ (bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ)
    (map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap π π' R p f f' Q Q' hθ)

/-- `bDeRhamCoefficientEquiv` extends `bDeRhamPlusCoefficientMap`. -/
@[simp]
theorem bDeRhamCoefficientEquiv_algebraMap (x : B⁺) :
    bDeRhamCoefficientEquiv π π' R p f f' Q Q' hθ (algebraMap B⁺ (BDeRham π R p f Q) x) =
      algebraMap B'⁺ (BDeRham π' R p f' Q') (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

/-- The inverse of `bDeRhamCoefficientEquiv` extends that of `bDeRhamPlusCoefficientEquiv`. -/
@[simp]
theorem bDeRhamCoefficientEquiv_symm_algebraMap (x : B'⁺) :
    (bDeRhamCoefficientEquiv π π' R p f f' Q Q' hθ).symm (algebraMap B'⁺ (BDeRham π' R p f' Q') x) =
      algebraMap B⁺ (BDeRham π R p f Q)
        ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm x) := by
  rw [RingEquiv.symm_apply_eq, bDeRhamCoefficientEquiv_algebraMap,
    bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientEquiv_symm]

end Surjective

end Etale

end TauCeti.RamifiedWittVector
