/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.CoefficientExtension

import TauCeti.RingTheory.Etale.Lifting
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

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
map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective, as it is for integral perfectoid `R`, then this map
is an isomorphism (`TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientEquiv`). Indeed the map
`W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']` is formally étale and an isomorphism modulo the ideals of
the untilt, both quotients being `R[1/π]`; hence it is an isomorphism modulo all powers of these
ideals. If the ideal of the untilt over `O` is finitely generated before completion, which also
holds for integral perfectoid `R`, the isomorphism respects the filtrations by powers of the ideal
of the untilt, and it extends to the period rings `B_dR`
(`TauCeti.RamifiedWittVector.bDeRhamCoefficientEquivOfFG`). The results about these ideals and about
`B_dR` are also stated for integral perfectoid `R`, without the suffix `_of_fg` or `OfFG`.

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
* `TauCeti.RamifiedWittVector.bDeRhamCoefficientEquivOfFG`,
  `TauCeti.RamifiedWittVector.bDeRhamCoefficientEquiv`: the isomorphism of the rings `B_dR`.

## Main results

* `TauCeti.RamifiedWittVector.fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap`: compatibility
  with Fontaine's maps.
* `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bDeRhamPlusMap`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_self`,
  `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientMap`: naturality, the
  case of unchanged coefficients, and transitivity.
* `TauCeti.RamifiedWittVector.bDeRhamPlusCoefficientMap_bijective`: the map is bijective under
  the same hypotheses.
* `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg`,
  `TauCeti.RamifiedWittVector.map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`: it carries the ideal
  of the untilt onto the ideal of the untilt, under the same hypotheses, if the ideal over `O` is
  finitely generated before completion.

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

/-- The extension of coefficients `W_π(R^(♭,Q))[1/π] → W_π'(R^(♭,Q'))[1/π']`. -/
noncomputable def coefficientMapAway : L →+* L' :=
  IsLocalization.Away.lift (algebraMap O W π) (g := (algebraMap W' L').comp coefficientMap) <| by
    let : Algebra O W' := .compHom W' (algebraMap O O')
    have : IsScalarTower O O' W' := .of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalization.Away (algebraMap O W' π) L' :=
      (IsLocalRing.isLocalization_away_algebraMap_iff (π := π) (ϖ := π') Fact.out Fact.out L').2
        inferInstance
    rw [RingHom.comp_apply, coefficientMap_algebraMap, ← IsScalarTower.algebraMap_apply O O' W']
    exact IsLocalization.Away.algebraMap_isUnit _

/-- `coefficientMapAway` extends `coefficientMap`. -/
@[simp]
theorem coefficientMapAway_algebraMap (x : W) :
    coefficientMapAway π π' R p f f' Q Q' (algebraMap W L x) =
      algebraMap W' L' (coefficientMap x) := by
  simp [coefficientMapAway]

/-- Without a change of the coefficients, the uniformizer or the polynomial, `coefficientMapAway` is
the identity. -/
@[simp]
theorem coefficientMapAway_self (x : L) : coefficientMapAway π π R p f f Q Q x = x := by
  have key : coefficientMapAway π π R p f f Q Q = .id L :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W π)) <| RingHom.ext fun y ↦ by simp
  exact congr($key x)

section Theta

variable (C : Type*) [CommRing C] [Algebra O C] [Algebra O' C] [Algebra R C] [IsScalarTower O R C]
  [IsScalarTower O' R C] [IsLocalization.Away (algebraMap O R π) C]
  [IsLocalization.Away (algebraMap O' R π') C]

/-- `coefficientMapAway` intertwines Fontaine's maps to `R[1/π] = R[1/π']`. -/
@[simp]
theorem fontaineThetaAway_coefficientMapAway (x : L) :
    fontaineThetaAway π' R p f' Q' C (coefficientMapAway π π' R p f f' Q Q' x) =
      fontaineThetaAway π R p f Q C x := by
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

/-- **Extension of coefficients for `B_dR⁺`**: the map from the completed local period ring of `R`
over `O` to the one over `O'` induced by `coefficientMapAway`. -/
noncomputable def bDeRhamPlusCoefficientMap : B⁺ →+* B'⁺ :=
  (AdicCompletion.mapₐ (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom
    (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge).toRingHom

/-- The defining formula of `bDeRhamPlusCoefficientMap`. -/
theorem bDeRhamPlusCoefficientMap_def :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' =
      (AdicCompletion.mapₐ (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom
        (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge).toRingHom :=
  (rfl)

/-- Modulo the `n`-th powers of the ideals of the untilt, `bDeRhamPlusCoefficientMap` is the map
induced by `coefficientMapAway`. -/
@[simp]
theorem evalₐ_bDeRhamPlusCoefficientMap (n : ℕ) (x : B⁺) :
    AdicCompletion.evalₐ (untiltIdeal π' R p f' Q') n
        (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      Ideal.quotientMap _ (coefficientMapAway π π' R p f f' Q Q')
        (Ideal.pow_le_comap_pow_of_le_comap (coefficientMapAway π π' R p f f' Q Q')
          (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge n)
        (AdicCompletion.evalₐ (untiltIdeal π R p f Q) n x) :=
  AdicCompletion.evalₐ_mapₐ _ _ n x

/-- Modulo the ideals of the untilt, `bDeRhamPlusCoefficientMap` is the map induced by
`coefficientMapAway`. -/
@[simp]
theorem evalOneₐ_bDeRhamPlusCoefficientMap (x : B⁺) :
    AdicCompletion.evalOneₐ (untiltIdeal π' R p f' Q')
        (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      Ideal.quotientMap _ (coefficientMapAway π π' R p f f' Q Q')
        (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge
        (AdicCompletion.evalOneₐ (untiltIdeal π R p f Q) x) :=
  AdicCompletion.evalOneₐ_mapₐ _ _ x

/-- `bDeRhamPlusCoefficientMap` extends `coefficientMapAway`. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_algebraMap_away (x : L) :
    bDeRhamPlusCoefficientMap π π' R p f f' Q Q' (algebraMap L B⁺ x) =
      algebraMap L' B'⁺ (coefficientMapAway π π' R p f f' Q Q' x) :=
  AdicCompletion.mapₐ_of _ _ x

/-- Without a change of the coefficients, the uniformizer or the polynomial,
`bDeRhamPlusCoefficientMap` is the identity. -/
@[simp]
theorem bDeRhamPlusCoefficientMap_self (x : B⁺) :
    bDeRhamPlusCoefficientMap π π R p f f Q Q x = x :=
  (AdicCompletion.mapₐ_congr (f₂ := AlgHom.id L L) (hf₂ := Ideal.comap_id _ |>.ge)
    (coefficientMapAway_self π R p f Q) x).trans congr($(AdicCompletion.mapₐ_id _) x)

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

/-- **`bDeRhamPlusCoefficientMap` intertwines Fontaine's maps** to `R[1/π] = R[1/π']`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap (C : Type*) [CommRing C] [Algebra O C]
    [Algebra O' C] [Algebra R C] [IsScalarTower O R C] [IsScalarTower O' R C]
    [IsLocalization.Away (algebraMap O R π) C] [IsLocalization.Away (algebraMap O' R π') C]
    (x : B⁺) :
    fontaineThetaBDeRhamPlus π' R p f' Q' C (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) =
      fontaineThetaBDeRhamPlus π R p f Q C x := by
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
  have hσ : bDeRhamPlusMap π p f Q P (g.restrictScalars O) x =
      AdicCompletion.mapₐ σ (untiltIdeal_le_comap_mapAway π p f Q P _) x := by
    rw [bDeRhamPlusMap_def]
    exact AdicCompletion.mapₐ_congr (f₁ := mapAway π p f Q P _) (f₂ := σ) (fun _ ↦ rfl) x
  have hτ (z : B'⁺) : bDeRhamPlusMap π' p f' Q' P' g z =
      AdicCompletion.mapₐ τ (untiltIdeal_le_comap_mapAway π' p f' Q' P' g) z := by
    rw [bDeRhamPlusMap_def]
    exact AdicCompletion.mapₐ_congr (f₁ := mapAway π' p f' Q' P' g) (f₂ := τ) (fun _ ↦ rfl) z
  rw [hσ, hτ]
  exact AdicCompletion.mapₐ_comm (coefficientMapAway π π' R p f f' Q Q').toIntAlgHom _
    (coefficientMapAway π π' S p f f' P P').toIntAlgHom _ σ _ τ _
    (fun y ↦ (coefficientMapAway_mapAway π π' p f f' Q Q' P P' g y).symm) x

end Naturality

section Transitivity

variable {O'' : Type*} [CommRing O''] [IsLocalRing O''] [Finite (ResidueField O'')] (π'' : O'')
  [Fact (maximalIdeal O'' = Ideal.span {π''})] [Fact (π'' ∈ nonZeroDivisors O'')] [Algebra O O'']
  [Algebra O' O''] [IsScalarTower O O' O''] [Algebra.IsIntegral O O'']
  [Algebra.IsIntegral O' O'']
  [Algebra O'' R] [IsScalarTower O' O'' R] [IsScalarTower O O'' R] (f'' : ℕ)
  [Fact (Nat.card (ResidueField O'') = p ^ f'')] [Fact (f'' ≠ 0)]
  [CharP (R ⧸ Ideal.span {algebraMap O'' R π''}) p]
  [IsAdicComplete (Ideal.span {algebraMap O'' R π''}) R] (Q'' : O''[X])
  [Fact (Q''.map (Ideal.Quotient.mk (Ideal.span {π''})) = X ^ Nat.card (ResidueField O''))]

/-- `coefficientMapAway` is transitive in towers `O → O' → O''`. -/
@[simp]
theorem coefficientMapAway_coefficientMapAway (x : L) :
    coefficientMapAway π' π'' R p f' f'' Q' Q'' (coefficientMapAway π π' R p f f' Q Q' x) =
      coefficientMapAway π π'' R p f f'' Q Q'' x := by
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
      bDeRhamPlusCoefficientMap π π'' R p f f'' Q Q'' x :=
  (AdicCompletion.mapₐ_mapₐ _ _ _ _ x).trans (AdicCompletion.mapₐ_congr
    (coefficientMapAway_coefficientMapAway π π' R p f f' Q Q' π'' f'' Q'') x)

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

/-- **The extension of coefficients of `B_dR⁺` is bijective** if `O` is `π`-adically complete, `O'`
is finite over `O`, `O'[1/π']` is formally étale over `O` and Fontaine's map
`W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective. The last condition holds if Fontaine's map
`W_π(R^(♭,Q)) → R` is surjective, by `surjective_fontaineThetaAway`. -/
theorem bDeRhamPlusCoefficientMap_bijective
    (hθ : Function.Surjective
      (fontaineThetaAway π R p f Q (Localization.Away (algebraMap O R π)))) :
    Function.Bijective (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') := by
  let C := Localization.Away (algebraMap O R π)
  let := coefficientAwayAlgebra π π' R p f f' Q Q'
  have : Algebra.FormallyEtale L L' := formallyEtale_coefficientMapAway π π' R p f f' Q Q'
  refine AdicCompletion.mapₐ_bijective _ _ (Algebra.FormallyEtale.quotientMap_pow_bijective
    (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').ge ⟨?_, fun y ↦ ?_⟩)
  · exact Ideal.quotientMap_injective' (comap_untiltIdeal_coefficientMapAway π π' R p f f' Q Q').le
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hθ (fontaineThetaAway π' R p f' Q' C y)
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, mem_untiltIdeal_iff π' R p f' Q' C, map_sub, ← hx,
      sub_eq_zero]
    exact fontaineThetaAway_coefficientMapAway π π' R p f f' Q Q' C x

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

/-- The inverse of `bDeRhamPlusCoefficientEquiv` is compatible with Fontaine's maps. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientEquiv_symm
    (C : Type*) [CommRing C] [Algebra O C] [Algebra O' C] [Algebra R C] [IsScalarTower O R C]
    [IsScalarTower O' R C] [IsLocalization.Away (algebraMap O R π) C]
    [IsLocalization.Away (algebraMap O' R π') C] (x : B'⁺) :
    fontaineThetaBDeRhamPlus π R p f Q C
        ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm x) =
      fontaineThetaBDeRhamPlus π' R p f' Q' C x := by
  rw [← fontaineThetaBDeRhamPlus_bDeRhamPlusCoefficientMap π π' R p f f' Q Q' C,
    bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientEquiv_symm]

variable (h : (untiltIdeal π R p f Q).FG)

include hθ h

/-- **The filtration of `B_dR⁺` does not depend on the coefficient ring**: the ideal of the untilt
over `O` generates the one over `O'`, under the hypotheses of `bDeRhamPlusCoefficientEquiv` (`O` is
`π`-adically complete, `O'` is finite over `O`, `O'[1/π']` is formally étale over `O` and Fontaine's
map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective) and if the ideal of the untilt over `O` is finitely
generated before completion. For `R` integral perfectoid, see
`map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap`. -/
theorem map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamPlusIdeal π' R p f' Q' := by
  rw [← comap_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q' h]
  exact Ideal.map_comap_of_surjective _
    (bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ).2 _

/-- An element generates the ideal of the untilt over `O` exactly when its image generates the one
over `O'`, under the hypotheses of `map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg`. -/
theorem bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff_of_fg {t : B⁺} :
    bDeRhamPlusIdeal π' R p f' Q' =
        Ideal.span {bDeRhamPlusCoefficientMap π π' R p f f' Q Q' t} ↔
      bDeRhamPlusIdeal π R p f Q = Ideal.span {t} := by
  have hspan : (Ideal.span {t}).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      Ideal.span {bDeRhamPlusCoefficientMap π π' R p f f' Q Q' t} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q' hθ h, ← hspan]
  exact (Ideal.relIsoOfBijective _
    (bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ)).symm.injective.eq_iff

/-- The elements inverted in `B_dR` over `O` correspond to those inverted in `B_dR` over `O'`, under
the hypotheses of `map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg`. -/
theorem map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap_of_fg :
    (bDeRhamSubmonoid π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamSubmonoid π' R p f' Q' := by
  have hb := bDeRhamPlusCoefficientMap_bijective π π' R p f f' Q Q' hθ
  rw [bDeRhamSubmonoid_def, bDeRhamSubmonoid_def, MonoidHom.map_mclosure]
  refine congrArg _ (Set.ext fun t ↦ ?_)
  obtain ⟨t, rfl⟩ := hb.2 t
  exact hb.1.mem_set_image.trans
    (bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff_of_fg π π' R p f f' Q Q' hθ h).symm

/-- **`B_dR` does not depend on the coefficient ring**: the isomorphism of the rings `B_dR` of `R`
over `O` and over `O'` that extends `bDeRhamPlusCoefficientEquiv`, under the hypotheses of the
latter (`O` is `π`-adically complete, `O'` is finite over `O`, `O'[1/π']` is formally étale over `O`
and Fontaine's map `W_π(R^(♭,Q))[1/π] → R[1/π]` is surjective) and if the ideal of the untilt over
`O` is finitely generated before completion. For `R` integral perfectoid, see
`bDeRhamCoefficientEquiv`. -/
noncomputable def bDeRhamCoefficientEquivOfFG : BDeRham π R p f Q ≃+* BDeRham π' R p f' Q' :=
  IsLocalization.ringEquivOfRingEquiv (M := bDeRhamSubmonoid π R p f Q)
    (T := bDeRhamSubmonoid π' R p f' Q') _ _ (bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ)
    (map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q' hθ h)

/-- `bDeRhamCoefficientEquivOfFG` extends `bDeRhamPlusCoefficientMap`. -/
@[simp]
theorem bDeRhamCoefficientEquivOfFG_algebraMap (x : B⁺) :
    bDeRhamCoefficientEquivOfFG π π' R p f f' Q Q' hθ h (algebraMap B⁺ (BDeRham π R p f Q) x) =
      algebraMap B'⁺ (BDeRham π' R p f' Q') (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

/-- The inverse of `bDeRhamCoefficientEquivOfFG` extends that of `bDeRhamPlusCoefficientEquiv`. -/
@[simp]
theorem bDeRhamCoefficientEquivOfFG_symm_algebraMap (x : B'⁺) :
    (bDeRhamCoefficientEquivOfFG π π' R p f f' Q Q' hθ h).symm
        (algebraMap B'⁺ (BDeRham π' R p f' Q') x) =
      algebraMap B⁺ (BDeRham π R p f Q)
        ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q' hθ).symm x) := by
  rw [RingEquiv.symm_apply_eq, bDeRhamCoefficientEquivOfFG_algebraMap,
    bDeRhamPlusCoefficientMap_bDeRhamPlusCoefficientEquiv_symm]

end Surjective

section IntegralPerfectoid

variable [IsIntegralPerfectoid p R]

/-- **The filtration of `B_dR⁺` does not depend on the coefficient ring**: for `R` integral
perfectoid, the ideal of the untilt over `O` generates the one over `O'`, if `O` is `π`-adically
complete, `O'` is finite over `O` and `O'[1/π']` is formally étale over `O`. -/
@[simp]
theorem map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap :
    (bDeRhamPlusIdeal π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamPlusIdeal π' R p f' Q' :=
  map_bDeRhamPlusIdeal_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q'
    (surjective_fontaineThetaAway π R p f Q _ surjective_fontaineTheta_of_isIntegralPerfectoid)
    (fg_untiltIdeal π R p f Q)

/-- For `R` integral perfectoid, an element generates the ideal of the untilt over `O` exactly when
its image generates the one over `O'`, if `O` is `π`-adically complete, `O'` is finite over `O` and
`O'[1/π']` is formally étale over `O`. -/
theorem bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff {t : B⁺} :
    bDeRhamPlusIdeal π' R p f' Q' =
        Ideal.span {bDeRhamPlusCoefficientMap π π' R p f f' Q Q' t} ↔
      bDeRhamPlusIdeal π R p f Q = Ideal.span {t} :=
  bDeRhamPlusIdeal_eq_span_bDeRhamPlusCoefficientMap_iff_of_fg π π' R p f f' Q Q'
    (surjective_fontaineThetaAway π R p f Q _ surjective_fontaineTheta_of_isIntegralPerfectoid)
    (fg_untiltIdeal π R p f Q)

/-- For `R` integral perfectoid, the elements inverted in `B_dR` over `O` correspond to those
inverted in `B_dR` over `O'`, if `O` is `π`-adically complete, `O'` is finite over `O` and
`O'[1/π']` is formally étale over `O`. -/
theorem map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap :
    (bDeRhamSubmonoid π R p f Q).map (bDeRhamPlusCoefficientMap π π' R p f f' Q Q') =
      bDeRhamSubmonoid π' R p f' Q' :=
  map_bDeRhamSubmonoid_bDeRhamPlusCoefficientMap_of_fg π π' R p f f' Q Q'
    (surjective_fontaineThetaAway π R p f Q _ surjective_fontaineTheta_of_isIntegralPerfectoid)
    (fg_untiltIdeal π R p f Q)

/-- **`B_dR` does not depend on the coefficient ring**: the isomorphism of the rings `B_dR` of the
integral perfectoid ring `R` over `O` and over `O'` that extends `bDeRhamPlusCoefficientEquiv`, if
`O` is `π`-adically complete, `O'` is finite over `O` and `O'[1/π']` is formally étale over `O`. -/
noncomputable def bDeRhamCoefficientEquiv : BDeRham π R p f Q ≃+* BDeRham π' R p f' Q' :=
  bDeRhamCoefficientEquivOfFG π π' R p f f' Q Q'
    (surjective_fontaineThetaAway π R p f Q _ surjective_fontaineTheta_of_isIntegralPerfectoid)
    (fg_untiltIdeal π R p f Q)

/-- `bDeRhamCoefficientEquiv` extends `bDeRhamPlusCoefficientMap`. -/
@[simp]
theorem bDeRhamCoefficientEquiv_algebraMap (x : B⁺) :
    bDeRhamCoefficientEquiv π π' R p f f' Q Q' (algebraMap B⁺ (BDeRham π R p f Q) x) =
      algebraMap B'⁺ (BDeRham π' R p f' Q') (bDeRhamPlusCoefficientMap π π' R p f f' Q Q' x) :=
  bDeRhamCoefficientEquivOfFG_algebraMap π π' R p f f' Q Q' _ _ x

/-- The inverse of `bDeRhamCoefficientEquiv` extends that of `bDeRhamPlusCoefficientEquiv`. -/
@[simp]
theorem bDeRhamCoefficientEquiv_symm_algebraMap (x : B'⁺) :
    (bDeRhamCoefficientEquiv π π' R p f f' Q Q').symm (algebraMap B'⁺ (BDeRham π' R p f' Q') x) =
      algebraMap B⁺ (BDeRham π R p f Q) ((bDeRhamPlusCoefficientEquiv π π' R p f f' Q Q'
        (surjective_fontaineThetaAway π R p f Q _
          surjective_fontaineTheta_of_isIntegralPerfectoid)).symm x) :=
  bDeRhamCoefficientEquivOfFG_symm_algebraMap π π' R p f f' Q Q' _ _ x

end IntegralPerfectoid

end Etale

end TauCeti.RamifiedWittVector
