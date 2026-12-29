/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Grading
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup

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
  `TauCeti.IsDiscreteValuationRing.coe_tameHom_eq_residue_iff`: having finite order, or being the
  residue of a given element of `R`, can also be tested on the tame symbol of the valuation.
* `TauCeti.IsDiscreteValuationRing.tameHom_degreeMap`: the ramification formula along a local
  homomorphism of discrete valuation rings.
* `TauCeti.IsDiscreteValuationRing.exists_ord_map_eq_mul`: the exponent in that formula exists.
* `TauCeti.IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap`: hence tame symbols of finite
  order stay of finite order along a local homomorphism.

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
theorem coe_tameHom_eq_residue_iff {x : degree K 2} {a : R} :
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

/-- Along a homomorphism `φ : R → R'` of discrete valuation rings, a compatible map `τ` of fraction
fields multiplies orders by a constant: the ramification index if `φ` is local, and zero if not. -/
theorem exists_ord_map_eq_mul {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R')
    (τ : K →+* K') (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a)) :
    ∃ e : ℤ, ∀ f, (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).ord (τ f) =
      e * (v).ord f := by
  let w := (valuation K' (_root_.IsDiscreteValuationRing.maximalIdeal R')).comap τ
  have hle {g : K} (hg : (v) g ≤ 1) : w g ≤ 1 := by
    obtain ⟨a, rfl⟩ := _root_.IsDiscreteValuationRing.exists_lift_of_le_one hg
    rw [Valuation.comap_apply, h]
    exact valuation_le_one _ _
  obtain ⟨t, ht⟩ := (v).ord_surjective (valuation_surjective _ _) 1
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  refine ⟨w.ord t, fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  -- The quotient `g` of `f` by a power of `t` is a unit of `R`, so `τ g` is a unit of `R'`.
  have hg0 : f / t ^ (v).ord f ≠ 0 := div_ne_zero hf (zpow_ne_zero _ ht0)
  have hg : (v) (f / t ^ (v).ord f) = 1 := by
    have := ((v).ord_eq_iff_valuation_eq_exp_neg ((v).ne_zero_iff.2 hg0) (n := 0)).1
      (by rw [(v).ord_div_zpow hf ht0, ht, mul_one, sub_self])
    simpa using this
  have hwg : w (f / t ^ (v).ord f) = 1 := (hle hg.le).antisymm <|
    (inv_le_one₀ (pos_iff_ne_zero.2 (w.ne_zero_iff.2 hg0))).1 <| by
      rw [← map_inv₀]
      exact hle (by rw [map_inv₀, hg, inv_one])
  have hw := w.ord_div_zpow hf ht0 ((v).ord f)
  rw [Valuation.ord_def, hwg, WithZero.log_one, neg_zero, eq_comm, sub_eq_zero, mul_comm] at hw
  rw [← hw, Valuation.ord_comap]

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
fields, a class with a tame symbol of finite order has an image with a tame symbol of finite
order. -/
theorem isOfFinAddOrder_tameHom_degreeMap {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (φ : R →+* R')
    [IsLocalHom φ] (τ : K →+* K') (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (φ a))
    {x : degree K 2} (hx : IsOfFinAddOrder (tameHom R K x)) :
    IsOfFinAddOrder (tameHom R' K' (degreeMap τ 2 x)) := by
  obtain ⟨e, he⟩ := exists_ord_map_eq_mul φ τ h
  rw [tameHom_degreeMap φ τ h he]
  exact (AddMonoidHom.isOfFinAddOrder _ hx).zsmul

end TauCeti.IsDiscreteValuationRing
