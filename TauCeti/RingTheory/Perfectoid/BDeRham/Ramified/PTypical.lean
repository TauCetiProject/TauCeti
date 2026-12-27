/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

import TauCeti.RingTheory.Ideal.KerRingEquiv
import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening

/-!
# The completed local period ring over `ℤ_p`

Mathlib's `BDeRhamPlus R p` is the completion of `W(PreTilt R p)[1/p]` along the kernel of the
`p`-typical Fontaine map. The ring `TauCeti.RamifiedWittVector.BDeRhamPlus π R p f Q` is built from
ramified Witt vectors and the twisted pretilt `R^(♭,Q)` instead. When the coefficient ring `O` has
uniformizer `p` and residue field `𝔽_p`, for instance `O = ℤ_[p]`, the two rings are isomorphic,
compatibly with the maps from the Witt vectors and with Fontaine's maps to `R[1/p]`. No perfectoid
hypothesis on `R` is needed: the isomorphism `W_O(R^(♭,Q)) ≃ W(PreTilt R p)` already carries one
Fontaine map to the other, so it carries one kernel onto the other, and completing along the kernels
gives the result.

## Main definitions

* `TauCeti.RamifiedWittVector.wittVectorPreTiltEquiv`: the isomorphism
  `W_O(R^(♭,Q)) ≃+* W(PreTilt R p)`.
* `TauCeti.RamifiedWittVector.bDeRhamPlusEquivPTypical`: the isomorphism of completed local period
  rings.

## Main results

* `TauCeti.RamifiedWittVector.bDeRhamPlusEquivPTypical_algebraMap`: it extends
  `wittVectorPreTiltEquiv`.
* `TauCeti.RamifiedWittVector.fontaineThetaBDeRhamPlus_bDeRhamPlusEquivPTypical`: it is compatible
  with Fontaine's maps.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §2.
* Mathlib's `Mathlib.RingTheory.Perfectoid.BDeRham`, the `p`-typical ring compared here.
-/

public section

namespace TauCeti.RamifiedWittVector

open _root_.IsLocalRing Polynomial Perfectoid TwistedPreTilt

variable {O : Type*} [CommRing O] {p f : ℕ} [Fact p.Prime]
  {R : Type*} [CommRing R] [Algebra O R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

attribute [local instance] charP_quotient_span_algebraMap isAdicComplete_span_algebraMap

variable [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {(p : O)})]
  [Fact ((p : O) ∈ nonZeroDivisors O)] [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  {Q : O[X]}
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {(p : O)})) = X ^ Nat.card (ResidueField O))]

local notation "W" => RamifiedWittVector (p : O)
  (TwistedPreTilt (Ideal.span {algebraMap O R p}) p f (Q.map (algebraMap O R)))
local notation "L" => Localization.Away (algebraMap O W p)
local notation "𝕎" => _root_.WittVector p (PreTilt R p)

/-- For uniformizer `p` and residue field `𝔽_p`, the isomorphism `W_O(R^(♭,Q)) ≃ W(PreTilt R p)`
along which `θ_Q` is Mathlib's Fontaine map. -/
noncomputable def wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) : W ≃+* 𝕎 :=
  (ringEquivWittVector hq).trans (_root_.WittVector.mapEquiv preTiltEquiv)

/-- `wittVectorPreTiltEquiv` acts on each Witt coordinate by `preTiltEquiv`. -/
@[simp]
theorem coeff_wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) (x : W) (n : ℕ) :
    (wittVectorPreTiltEquiv hq x).coeff n = preTiltEquiv (x.coeff n) := by
  rw [wittVectorPreTiltEquiv, RingEquiv.trans_apply, _root_.WittVector.coeff_mapEquiv,
    coeff_ringEquivWittVector]

/-- `wittVectorPreTiltEquiv` intertwines `θ_Q` with Mathlib's Fontaine map. -/
@[simp]
theorem fontaineTheta_wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) (x : W) :
    _root_.WittVector.fontaineTheta R p (wittVectorPreTiltEquiv hq x) = fontaineTheta x := by
  rw [wittVectorPreTiltEquiv, RingEquiv.trans_apply, _root_.WittVector.mapEquiv_apply,
    fontaineTheta_eq_wittVector_fontaineTheta hq x, RingEquiv.toRingHom_eq_coe]

/-- `wittVectorPreTiltEquiv` after inverting `p`. -/
noncomputable def awayWittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) :
    L ≃+* Localization.Away (p : 𝕎) :=
  IsLocalization.ringEquivOfRingEquiv (M := .powers (algebraMap O W p))
    (T := Submonoid.powers (p : 𝕎)) _ _ (wittVectorPreTiltEquiv hq) (by simp)

/-- `awayWittVectorPreTiltEquiv` extends `wittVectorPreTiltEquiv`. -/
@[simp]
theorem awayWittVectorPreTiltEquiv_algebraMap (hq : Nat.card (ResidueField O) = p) (x : W) :
    awayWittVectorPreTiltEquiv hq (algebraMap W L x) =
      algebraMap 𝕎 (Localization.Away (p : 𝕎)) (wittVectorPreTiltEquiv hq x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ _

local instance : IsLocalization.Away (algebraMap O R p) (Localization.Away (p : R)) := by
  rw [map_natCast]
  infer_instance

/-- `awayWittVectorPreTiltEquiv` intertwines Fontaine's maps to `R[1/p]`. -/
@[simp]
theorem fontaineThetaInvertP_awayWittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p)
    (x : L) :
    fontaineThetaInvertP R p (awayWittVectorPreTiltEquiv hq x) =
      fontaineThetaAway (p : O) R p f Q (Localization.Away (p : R)) x := by
  have key : (fontaineThetaInvertP R p).comp
      (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) =
      (fontaineThetaAway (p : O) R p f Q (Localization.Away (p : R)) :
        L →+* Localization.Away (p : R)) :=
    IsLocalization.ringHom_ext (.powers (algebraMap O W p)) (RingHom.ext fun y ↦ by simp)
  exact congr($key x)

/-- The ideal of the untilt corresponds to the kernel of Mathlib's Fontaine map after inverting
`p`. -/
theorem map_untiltIdeal_awayWittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) :
    (untiltIdeal (p : O) R p f Q).map
        (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) =
      RingHom.ker (fontaineThetaInvertP R p) := by
  refine ((RingHom.ker_comp_ringEquiv_eq_iff _ _ _).1 ?_).symm
  rw [← ker_fontaineThetaAway (p : O) R p f Q (Localization.Away (p : R))]
  exact congrArg RingHom.ker (RingHom.ext (fontaineThetaInvertP_awayWittVectorPreTiltEquiv hq))

/-- **For uniformizer `p` and residue field `𝔽_p`, `B_dR⁺` is Mathlib's `BDeRhamPlus R p`**, for
every polynomial `Q ≡ X ^ p` modulo `p`. -/
noncomputable def bDeRhamPlusEquivPTypical (hq : Nat.card (ResidueField O) = p) :
    BDeRhamPlus (p : O) R p f Q ≃+* _root_.BDeRhamPlus R p :=
  letI := (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)).toRingHom.toAlgebra
  (AdicCompletion.congrₐ (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (.ofCommutes (awayWittVectorPreTiltEquiv hq) fun _ ↦ rfl)
    (map_untiltIdeal_awayWittVectorPreTiltEquiv hq)).toRingEquiv

/-- `bDeRhamPlusEquivPTypical` extends `awayWittVectorPreTiltEquiv`. -/
@[simp]
theorem bDeRhamPlusEquivPTypical_algebraMap_away (hq : Nat.card (ResidueField O) = p) (x : L) :
    bDeRhamPlusEquivPTypical hq (algebraMap L (BDeRhamPlus (p : O) R p f Q) x) =
      algebraMap _ (_root_.BDeRhamPlus R p) (awayWittVectorPreTiltEquiv hq x) :=
  letI := (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)).toRingHom.toAlgebra
  AdicCompletion.congrₐ_of (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (.ofCommutes (awayWittVectorPreTiltEquiv hq) fun _ ↦ rfl) _ x

/-- `bDeRhamPlusEquivPTypical` extends `wittVectorPreTiltEquiv`. -/
@[simp]
theorem bDeRhamPlusEquivPTypical_algebraMap (hq : Nat.card (ResidueField O) = p) (x : W) :
    bDeRhamPlusEquivPTypical hq (algebraMap W (BDeRhamPlus (p : O) R p f Q) x) =
      toBDeRhamPlus R p (wittVectorPreTiltEquiv hq x) := by
  rw [IsScalarTower.algebraMap_apply W L, bDeRhamPlusEquivPTypical_algebraMap_away,
    awayWittVectorPreTiltEquiv_algebraMap, toBDeRhamPlus_apply]

/-- `bDeRhamPlusEquivPTypical` intertwines Fontaine's maps to `R[1/p]`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusEquivPTypical (hq : Nat.card (ResidueField O) = p)
    (x : BDeRhamPlus (p : O) R p f Q) :
    fontaineThetaBDeRhamPlus R p (bDeRhamPlusEquivPTypical hq x) =
      thetaBDeRhamPlus (p : O) R p f Q (Localization.Away (p : R)) x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (untiltIdeal (p : O) R p f Q) 1 x)
  rw [thetaBDeRhamPlus_eq_of_evalOneₐ (p : O) R p f Q _
    (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hy.symm)]
  refine (fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p _ _
    (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one ?_)).trans
      (fontaineThetaInvertP_awayWittVectorPreTiltEquiv hq y)
  let := (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)).toRingHom.toAlgebra
  refine (AdicCompletion.evalₐ_congrₐ (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (.ofCommutes (awayWittVectorPreTiltEquiv hq) fun _ ↦ rfl) _ 1 x).trans ?_
  rw [← hy]
  exact Ideal.quotientMap_mk ..

end TauCeti.RamifiedWittVector
