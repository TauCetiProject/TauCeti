/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Grading
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-!
# The tame symbol of a discrete valuation ring on Milnor K-theory

Let `R` be a discrete valuation ring with fraction field `K` and residue field `κ`. The tame symbol
of the normalized valuation of `R` is a homomorphism `K₂ᴹ(K) → κˣ`
(`TauCeti.IsDiscreteValuationRing.tameHom`), written additively. Its value on `{f, g}` is the
residue of any unit `a` of `R` whose image in `K` is the tame unit
`(-1) ^ (ord f * ord g) * f ^ ord g * g ^ (-ord f)`
(`TauCeti.IsDiscreteValuationRing.tameHom_degreeTwoEquiv_symm_symbol_of_algebraMap_eq`).

## Main definitions

* `TauCeti.IsDiscreteValuationRing.tameHom R K`: the tame symbol of `R` on `K₂ᴹ(K)`.

## Main results

* `TauCeti.IsDiscreteValuationRing.tameHom_eq_zero_iff_tameSymbolHom`: its kernel is that of the
  tame symbol of the valuation.
* `TauCeti.IsDiscreteValuationRing.isOfFinAddOrder_tameHom_iff` and
  `TauCeti.IsDiscreteValuationRing.coe_toMul_tameHom_eq_residue_iff`: having finite order, or
  being the residue of a given element of `R`, can also be tested on the tame symbol of the
  valuation.
* `TauCeti.IsDiscreteValuationRing.tameHom_degreeMap`: the ramification formula along a local
  homomorphism of discrete valuation rings.
* `TauCeti.IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap_iff`: finite order of a tame
  symbol can be tested after a local homomorphism, and so in any fraction field.

## References

* C. Weibel, *The K-book*, Lemma III.6.3 and Remark III.6.3.1.
-/

public section

open IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.IsDiscreteValuationRing

open MilnorK

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The normalized valuation on `K`. -/
local notation "v" => valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R)

/-- The **tame symbol of a discrete valuation ring** `R` with fraction field `K`, as a homomorphism
from `K₂ᴹ(K)` to the units of the residue field of `R`, written additively. -/
noncomputable def tameHom :
    degree K 2 →+ Additive (IsLocalRing.ResidueField R)ˣ :=
  (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv
    (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm :
      _ ≃* IsLocalRing.ResidueField R)).toAdditive.toAddMonoidHom.comp
    ((v).tameSymbolHom.comp (degreeTwoEquiv K).toLinearMap.toAddMonoidHom)

variable {R K}

/-- The tame symbol of `R` vanishes on a class exactly when the tame symbol of the normalized
valuation of `R` does. -/
theorem tameHom_eq_zero_iff_tameSymbolHom (x : degree K 2) :
    tameHom R K x = 0 ↔ (v).tameSymbolHom (degreeTwoEquiv K x) = 0 := by
  simp [tameHom]

/-- The tame symbol of `R` at a class has finite order exactly when the tame symbol of the
normalized valuation of `R` does. -/
theorem isOfFinAddOrder_tameHom_iff (x : degree K 2) :
    IsOfFinAddOrder (tameHom R K x) ↔ IsOfFinAddOrder ((v).tameSymbolHom (degreeTwoEquiv K x)) := by
  simp only [isOfFinAddOrder_iff_nsmul_eq_zero, ← map_nsmul, tameHom_eq_zero_iff_tameSymbolHom]

/-- The tame symbol of `R` at a class is the residue of `a : R` exactly when the tame symbol of the
normalized valuation of `R` is the residue of the image of `a` in the valuation ring. -/
theorem coe_toMul_tameHom_eq_residue_iff {x : degree K 2} {a : R} :
    ((tameHom R K x).toMul : IsLocalRing.ResidueField R) = IsLocalRing.residue R a ↔
      (((v).tameSymbolHom (degreeTwoEquiv K x)).toMul :
        IsLocalRing.ResidueField (v).valuationSubring) =
          IsLocalRing.residue _ ⟨algebraMap R K a, valuation_le_one _ a⟩ := by
  let e := _root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)
  have hx : ((tameHom R K x).toMul : IsLocalRing.ResidueField R) =
      IsLocalRing.ResidueField.mapEquiv e.symm
        (((v).tameSymbolHom (degreeTwoEquiv K x)).toMul :
          IsLocalRing.ResidueField (v).valuationSubring) :=
    -- `tameHom` is by definition the valuative tame symbol followed by this isomorphism.
    rfl
  have hea : e.symm ⟨_, valuation_le_one _ a⟩ = a := by
    rw [RingEquiv.symm_apply_eq]
    ext
    simp [e]
  have hres : IsLocalRing.ResidueField.mapEquiv e.symm
      (IsLocalRing.residue _ ⟨_, valuation_le_one _ a⟩) = IsLocalRing.residue R a := by
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    exact congrArg _ hea
  rw [hx, ← hres, EmbeddingLike.apply_eq_iff_eq]

/-- **The tame symbol of `R` at `{f, g}` is the residue of the tame unit of `f` and `g`**, that is,
of any unit `a` of `R` whose image in `K` is that tame unit. -/
theorem tameHom_degreeTwoEquiv_symm_symbol_of_algebraMap_eq {f g : Kˣ} {a : Rˣ}
    (h : algebraMap R K a = (v).tameUnit f g) :
    tameHom R K ((degreeTwoEquiv K).symm (SymbolGroup.symbol f g)) =
      Additive.ofMul (Units.map (IsLocalRing.residue R : R →* _) a) := by
  have ha : (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm
      ((v).valuationSubring.unitGroupMulEquiv ⟨_, (v).tameUnit_mem_unitGroup f g⟩) = a := by
    rw [RingEquiv.symm_apply_eq]
    ext
    simp [h]
  have hres : Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv
      (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)).symm :
        _ ≃* IsLocalRing.ResidueField R)
        ((v).tameSymbol f g) = Units.map (IsLocalRing.residue R : R →* _) a := by
    ext
    simp only [Units.coe_mapEquiv, Units.coe_map, MonoidHom.coe_ofClass, Valuation.tameSymbol_def,
      ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← ha]
    -- The isomorphism of residue fields appears as an isomorphism of monoids, which by definition
    -- has the same values.
    exact (IsLocalRing.ResidueField.mapEquiv_apply _ _).trans
      (IsLocalRing.ResidueField.map_residue _ _)
  simp [tameHom, hres]

/-- The tame unit of two elements of `Kˣ` is the image of a unit of `R`. -/
theorem exists_algebraMap_eq_tameUnit (f g : Kˣ) :
    ∃ a : Rˣ, algebraMap R K a = (v).tameUnit f g := by
  refine ⟨Units.map (_root_.IsDiscreteValuationRing.equivValuationSubring (A := R)
    (K := K)).symm.toMonoidHom
      ((v).valuationSubring.unitGroupMulEquiv ⟨_, (v).tameUnit_mem_unitGroup f g⟩), ?_⟩
  simp [← _root_.IsDiscreteValuationRing.coe_equivValuationSubring]

/-- **The ramification formula for the tame symbol of discrete valuation rings.** Let `φ : R → R'`
be a local homomorphism of discrete valuation rings and let `τ : K → K'` be a compatible map of
fraction fields which multiplies orders by `e`. Then the tame symbol of `R'` on the image of a class
of `K₂ᴹ(K)` is the `e`-th power of the image of its tame symbol under the map of residue fields. -/
theorem tameHom_degreeMap {R' K' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R') [IsLocalHom φ] (τ : K →+* K')
    (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a)) {e : ℤ}
    (he : ∀ f, (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).ord (τ f) =
      e * (v).ord f) (x : degree K 2) :
    tameHom R' K' (degreeMap τ 2 x) =
      e • (Units.map (IsLocalRing.ResidueField.map φ : _ →* _)).toAdditive (tameHom R K x) := by
  obtain ⟨x, rfl⟩ := (degreeTwoEquiv K).symm.surjective x
  induction x using SymbolGroup.induction_on with
  | add x y hx hy => simp only [map_add, zsmul_add, hx, hy]
  | symbol f g =>
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_tameUnit (R := R) f g
    let _ := τ.toAlgebra
    have hu := congrArg Units.val ((v).tameUnit_map_algebraMap
      (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')) he f g)
    rw [RingHom.algebraMap_toAlgebra] at hu
    have hφ : Units.map (algebraMap R' K' : R' →* K') (Units.map (φ : R →* R') a) =
        Units.map (τ : K →* K') ((v).tameUnit f g) := by
      ext
      simp [← h, ha]
    have hae : algebraMap R' K' ((Units.map (φ : R →* R') a ^ e : R'ˣ) : R') =
        (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).tameUnit
          (Units.map (τ : K →* K') f) (Units.map (τ : K →* K') g) := by
      refine Eq.trans ?_ hu.symm
      rw [← MonoidHom.coe_ofClass (algebraMap R' K'), ← Units.coe_map, map_zpow, hφ]
    have hsymbol : degreeMap τ 2 ((degreeTwoEquiv K).symm (SymbolGroup.symbol f g)) =
        (degreeTwoEquiv K').symm (SymbolGroup.symbol (Units.map (τ : K →* K') f)
          (Units.map (τ : K →* K') g)) := by
      ext
      simp
    have hres : Units.map (IsLocalRing.residue R' : R' →* IsLocalRing.ResidueField R')
        (Units.map (φ : R →* R') a) =
        Units.map (IsLocalRing.ResidueField.map φ : _ →* _)
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) a) := by
      ext
      simp
    rw [hsymbol, tameHom_degreeTwoEquiv_symm_symbol_of_algebraMap_eq hae,
      tameHom_degreeTwoEquiv_symm_symbol_of_algebraMap_eq ha, map_zpow, ofMul_zpow,
      hres, MonoidHom.toAdditive_apply_apply, toMul_ofMul]

/-- Along a local homomorphism of discrete valuation rings and a compatible map `τ` of fraction
fields, a class has a tame symbol of finite order exactly when its image has. In particular, for the
identity of `R`, finite order can be tested in any fraction field of `R`. -/
theorem isOfFinAddOrder_tameHom_degreeMap_iff {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R')
    [IsLocalHom φ] (τ : K →+* K') (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a))
    {x : degree K 2} :
    IsOfFinAddOrder (tameHom R' K' (degreeMap τ 2 x)) ↔ IsOfFinAddOrder (tameHom R K x) := by
  -- Mathlib compares the two valuations along a tower of algebras; the exponent is the ramification
  -- index.
  let := φ.toAlgebra
  let := τ.toAlgebra
  let := (τ.comp (algebraMap R K)).toAlgebra
  have : IsLocalHom (algebraMap R R') := ‹IsLocalHom φ›
  have : IsScalarTower R K K' := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' K' := .of_algebraMap_eq h
  have : Module.IsTorsionFree R R' := Module.isTorsionFree_iff_algebraMap_injective.2 <|
    .of_comp (f := algebraMap R' K') <| by
      rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq R R' K']
      exact τ.injective.comp (IsFractionRing.injective R K)
  let p := _root_.IsDiscreteValuationRing.maximalIdeal R
  let q := _root_.IsDiscreteValuationRing.maximalIdeal R'
  have : q.asIdeal.LiesOver p.asIdeal :=
    inferInstanceAs ((IsLocalRing.maximalIdeal R').LiesOver (IsLocalRing.maximalIdeal R))
  have he (f : K) : (valuation K' q).ord (τ f) = (q.asIdeal.ramificationIdx R : ℤ) * (v).ord f := by
    rw [Valuation.ord_def, ← RingHom.algebraMap_toAlgebra τ, ← valuation_liesOver K' p q,
      WithZero.log_pow, nsmul_eq_mul, Valuation.ord_def, mul_neg]
  have he0 : q.asIdeal.ramificationIdx R ≠ 0 :=
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' q.asIdeal p.ne_bot).ne'
  have hinj : Function.Injective (Units.map ((IsLocalRing.ResidueField.map φ :
      IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField R') :
        IsLocalRing.ResidueField R →* IsLocalRing.ResidueField R')) :=
    Units.map_injective (RingHom.injective _)
  rw [tameHom_degreeMap φ τ h he, natCast_zsmul, isOfFinAddOrder_nsmul, or_iff_left he0,
    MonoidHom.toAdditive_apply_apply, isOfFinAddOrder_ofMul_iff, hinj.isOfFinOrder_iff,
    ← isOfFinAddOrder_ofMul_iff, ofMul_toMul]

end TauCeti.IsDiscreteValuationRing
