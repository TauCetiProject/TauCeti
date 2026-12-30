/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

import TauCeti.RingTheory.Ideal.KerRingEquiv
import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.Map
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

* `TauCeti.RamifiedWittVector.awayWittVectorPreTiltEquiv`: the isomorphism
  `TauCeti.RamifiedWittVector.wittVectorPreTiltEquiv` after inverting `p`.
* `TauCeti.RamifiedWittVector.bDeRhamPlusEquivPTypical`: the isomorphism of completed local period
  rings.

## Main results

* `TauCeti.RamifiedWittVector.surjective_fontaineThetaAway_iff_surjective_fontaineThetaInvertP`:
  after inverting `p`, one Fontaine map is surjective exactly when the other one is.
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

/-- Fontaine's map after inverting `p` is surjective exactly when Mathlib's `p`-typical one is, for
every localization `C` of `R` away from the image of `p`. -/
theorem surjective_fontaineThetaAway_iff_surjective_fontaineThetaInvertP
    (hq : Nat.card (ResidueField O) = p) (C : Type*) [CommRing C] [Algebra O C] [Algebra R C]
    [IsScalarTower O R C] [IsLocalization.Away (algebraMap O R p) C] :
    Function.Surjective (fontaineThetaAway (p : O) R p f Q C) ↔
      Function.Surjective (fontaineThetaInvertP R p) := by
  rw [surjective_fontaineThetaAway_iff (p : O) R p f Q C (Localization.Away (p : R)),
    ← (awayWittVectorPreTiltEquiv (R := R) (f := f) (Q := Q) hq).surjective.of_comp_iff]
  exact iff_of_eq (congrArg _
    (_root_.funext (fontaineThetaInvertP_awayWittVectorPreTiltEquiv hq)).symm)

/-- The ideal of the untilt corresponds to the kernel of Mathlib's Fontaine map after inverting
`p`. -/
theorem map_untiltIdeal_awayWittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) :
    (untiltIdeal (p : O) R p f Q).map
        (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) =
      RingHom.ker (fontaineThetaInvertP R p) := by
  refine ((RingHom.ker_comp_ringEquiv_eq_iff _ _ _).1 ?_).symm
  rw [← ker_fontaineThetaAway (p : O) R p f Q (Localization.Away (p : R))]
  exact congrArg RingHom.ker (RingHom.ext (fontaineThetaInvertP_awayWittVectorPreTiltEquiv hq))

/-- `awayWittVectorPreTiltEquiv` carries the powers of the ideal of the untilt into the powers of
the kernel of Mathlib's Fontaine map. -/
theorem untiltIdeal_pow_le_comap_awayWittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p)
    (n : ℕ) :
    untiltIdeal (p : O) R p f Q ^ n ≤ (RingHom.ker (fontaineThetaInvertP R p) ^ n).comap
      ((awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) :
        L →+* Localization.Away (p : 𝕎)) := by
  rw [← map_untiltIdeal_awayWittVectorPreTiltEquiv (f := f) (Q := Q) hq, ← Ideal.map_pow]
  exact Ideal.le_comap_map

/-- `W(PreTilt R p)[1/p]` as an algebra along `awayWittVectorPreTiltEquiv`. This is only used to
apply the lemmas about `AdicCompletion.congrₐ`, which are stated for algebra isomorphisms.
`RingEquiv.toIntAlgEquiv` cannot replace it: Lean does not identify its `ℤ`-actions with those of
the `ℤ`-algebra structures of the two localizations. -/
private noncomputable abbrev awayWittVectorPreTiltAlgebra (hq : Nat.card (ResidueField O) = p) :
    Algebra L (Localization.Away (p : 𝕎)) :=
  (awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)).toRingHom.toAlgebra

/-- `awayWittVectorPreTiltEquiv` as an isomorphism of algebras. It commutes with the structure maps
by the definition of `awayWittVectorPreTiltAlgebra`. Its underlying map is
`awayWittVectorPreTiltEquiv` by definition; the proofs about `bDeRhamPlusEquivPTypical` below use
this to apply the lemmas about `AdicCompletion.congrₐ`. -/
private noncomputable abbrev awayWittVectorPreTiltAlgEquiv (hq : Nat.card (ResidueField O) = p) :
    letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
    L ≃ₐ[L] Localization.Away (p : 𝕎) :=
  letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
  .ofCommutes (awayWittVectorPreTiltEquiv hq) fun _ ↦ rfl

/-- **For uniformizer `p` and residue field `𝔽_p`, `B_dR⁺` is Mathlib's `BDeRhamPlus R p`**, for
every polynomial `Q ≡ X ^ p` modulo `p`. -/
noncomputable def bDeRhamPlusEquivPTypical (hq : Nat.card (ResidueField O) = p) :
    BDeRhamPlus (p : O) R p f Q ≃+* _root_.BDeRhamPlus R p :=
  letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
  (AdicCompletion.congrₐ (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (awayWittVectorPreTiltAlgEquiv hq) (map_untiltIdeal_awayWittVectorPreTiltEquiv hq)).toRingEquiv

/-- Modulo the `n`-th powers of the ideals, `bDeRhamPlusEquivPTypical` is the map induced by
`awayWittVectorPreTiltEquiv`. -/
@[simp]
theorem evalₐ_bDeRhamPlusEquivPTypical (hq : Nat.card (ResidueField O) = p) (n : ℕ)
    (x : BDeRhamPlus (p : O) R p f Q) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n
        (bDeRhamPlusEquivPTypical hq x) =
      Ideal.quotientMap _ ((awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) :
          L →+* Localization.Away (p : 𝕎))
        (untiltIdeal_pow_le_comap_awayWittVectorPreTiltEquiv hq n)
        (AdicCompletion.evalₐ (untiltIdeal (p : O) R p f Q) n x) :=
  letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
  AdicCompletion.evalₐ_congrₐ (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (awayWittVectorPreTiltAlgEquiv hq) (map_untiltIdeal_awayWittVectorPreTiltEquiv hq) n x

/-- Modulo the ideals themselves, `bDeRhamPlusEquivPTypical` is the map induced by
`awayWittVectorPreTiltEquiv`. -/
@[simp]
theorem evalOneₐ_bDeRhamPlusEquivPTypical (hq : Nat.card (ResidueField O) = p)
    (x : BDeRhamPlus (p : O) R p f Q) :
    AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))
        (bDeRhamPlusEquivPTypical hq x) =
      Ideal.quotientMap _ ((awayWittVectorPreTiltEquiv hq : L ≃+* Localization.Away (p : 𝕎)) :
          L →+* Localization.Away (p : 𝕎))
        (Ideal.map_le_iff_le_comap.1 (map_untiltIdeal_awayWittVectorPreTiltEquiv hq).le)
        (AdicCompletion.evalOneₐ (untiltIdeal (p : O) R p f Q) x) :=
  letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
  AdicCompletion.evalOneₐ_congrₐ (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (awayWittVectorPreTiltAlgEquiv hq) (map_untiltIdeal_awayWittVectorPreTiltEquiv hq) x

/-- `bDeRhamPlusEquivPTypical` extends `awayWittVectorPreTiltEquiv`. -/
@[simp]
theorem bDeRhamPlusEquivPTypical_algebraMap_away (hq : Nat.card (ResidueField O) = p) (x : L) :
    bDeRhamPlusEquivPTypical hq (algebraMap L (BDeRhamPlus (p : O) R p f Q) x) =
      algebraMap _ (_root_.BDeRhamPlus R p) (awayWittVectorPreTiltEquiv hq x) :=
  letI := awayWittVectorPreTiltAlgebra (R := R) (f := f) (Q := Q) hq
  AdicCompletion.congrₐ_of (R := L) (I' := RingHom.ker (fontaineThetaInvertP R p))
    (awayWittVectorPreTiltAlgEquiv hq) (map_untiltIdeal_awayWittVectorPreTiltEquiv hq) x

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
    TauCeti.fontaineThetaBDeRhamPlus R p (bDeRhamPlusEquivPTypical hq x) =
      fontaineThetaBDeRhamPlus (p : O) R p f Q (Localization.Away (p : R)) x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (untiltIdeal (p : O) R p f Q) x)
  rw [fontaineThetaBDeRhamPlus_eq_of_evalOneₐ (p : O) R p f Q _ hy.symm,
    ← fontaineThetaInvertP_awayWittVectorPreTiltEquiv hq]
  refine TauCeti.fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p _ _ ?_
  rw [evalOneₐ_bDeRhamPlusEquivPTypical, ← hy, Ideal.quotientMap_mk, RingHom.coe_coe]

end TauCeti.RamifiedWittVector
