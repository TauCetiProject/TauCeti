/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.WeightedEval.Hom
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic

/-!
# Evaluation and functoriality for `tateSeries`

This module connects the uncompleted restricted power-series ring `TauCeti.Huber.tateSeries N A`
with Wedhorn's evaluation (`TauCeti.Huber.weightedEval` and `TauCeti.Huber.weightedEvalHom`) at
power-bounded tuples.

## Main results

* `TauCeti.Huber.weightedEval_tateSeries_jacobian`: evaluation of the formal Jacobian determinant
  `tateSeries.jacobian F` commutes with `weightedEval` at power-bounded tuples.
* `TauCeti.Huber.map_weightedEval_tateSeries`: compatibility of `weightedEval` on `tateSeries`
  with continuous ring homomorphisms, and `TauCeti.Huber.map_weightedEval_tateSeries_comp`: the
  same along a continuous homomorphism on coefficients.
* `TauCeti.Huber.Pair.Hom.map_weightedEval_tateSeries`: the same for morphisms of Huber pairs and
  tuples of integral elements.
* `TauCeti.Huber.weightedEval_smul_tateSeries`: evaluation commutes with multiplication by
  constants.
-/

public section

namespace TauCeti.Huber

/-- **Evaluating the formal Jacobian determinant `tateSeries.jacobian F`** at a power-bounded tuple
`x` along a ring homomorphism `φ` continuous at `0` computes the determinant of the evaluated
Jacobian matrix `(weightedEval φ x (∂ⱼFᵢ))`. -/
theorem weightedEval_tateSeries_jacobian
    {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
    {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [NonarchimedeanRing C] [CompleteSpace C] [T3Space C]
    {φ : A →+* C} (hφ : ContinuousAt φ 0)
    {N : ℕ} {x : Fin N → C} (hx : ∀ i, IsPowerBounded (x i))
    (F : Fin N → tateSeries N A) :
    weightedEval φ x (tateSeries.jacobian F : MvPowerSeries (Fin N) A) =
      (Matrix.of fun i j ↦
        weightedEval φ x (MvPowerSeries.pderiv j (F i : MvPowerSeries (Fin N) A))).det := by
  rw [← coe_weightedEvalHom isWeightFamily_one_weight hφ
      ((isWeightBounded_one_weight_iff_forall_isPowerBounded φ x).mpr hx),
    tateSeries.jacobian_def, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp

/-- **Compatibility of `weightedEval` on `tateSeries` with continuous ring homomorphisms:** if
`φ : C →+* C'` is continuous into a Hausdorff nonarchimedean ring `C'` and `x : Fin N → C` consists
of power-bounded elements, then evaluating `g : tateSeries N C` at `x` and applying `φ` agrees with
evaluating `tateSeries.mapRingHom hφ g` at `φ ∘ x`. -/
theorem map_weightedEval_tateSeries
    {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [NonarchimedeanRing C] [CompleteSpace C]
    {C' : Type*} [CommRing C'] [TopologicalSpace C'] [NonarchimedeanRing C'] [T2Space C']
    {φ : C →+* C'} (hφ : Continuous φ)
    {N : ℕ} {x : Fin N → C} (hx : ∀ l, IsPowerBounded (x l)) (g : tateSeries N C) :
    φ (weightedEval (RingHom.id C) x (g : MvPowerSeries (Fin N) C)) =
      weightedEval (RingHom.id C') (fun l ↦ φ (x l))
        (tateSeries.mapRingHom hφ g : MvPowerSeries (Fin N) C') := by
  have hid : ContinuousAt (RingHom.id C) 0 := continuous_id.continuousAt
  have hsum := (hasSum_weightedEval_of_forall_isPowerBounded hid hx
    (mem_weightedRestrictedSubring.mp g.property)).map φ hφ
  have hsum' : HasSum (weightedEvalTerm (RingHom.id C') (fun l ↦ φ (x l))
      (tateSeries.mapRingHom hφ g : MvPowerSeries (Fin N) C'))
      (φ (weightedEval (RingHom.id C) x (g : MvPowerSeries (Fin N) C))) := by
    convert hsum using 1
    ext ν
    simp [weightedEvalTerm_def, map_prod]
  symm
  rw [weightedEval_def]
  exact hsum'.tsum_eq

section Coefficients

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C]
  [CompleteSpace C] {φ : A →+* C} {N : ℕ} {x : Fin N → C}

/-- Let `φ : A → C` and `ψ : C → C'` be continuous homomorphisms of nonarchimedean rings, with `C`
complete and `C'` Hausdorff. At a tuple of power-bounded elements of `C`, applying `ψ` to the value
of a restricted series along `φ` gives its value along `ψ ∘ φ` at the image of the tuple. -/
theorem map_weightedEval_tateSeries_comp
    {C' : Type*} [CommRing C'] [TopologicalSpace C'] [NonarchimedeanRing C'] [T2Space C']
    {ψ : C →+* C'} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hx : ∀ i, IsPowerBounded (x i)) (g : tateSeries N A) :
    ψ (weightedEval φ x (g : MvPowerSeries (Fin N) A)) =
      weightedEval (ψ.comp φ) (fun i ↦ ψ (x i)) (g : MvPowerSeries (Fin N) A) := by
  simpa only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq,
    RingHom.id_comp] using map_weightedEval_tateSeries hψ hx (tateSeries.mapRingHom hφ g)

/-- Let `φ : A → C` be a continuous homomorphism of nonarchimedean rings, with `C` complete and
Hausdorff. At a tuple of power-bounded elements of `C`, evaluating `a • g` along `φ` gives `φ a`
times the value of `g`. -/
theorem weightedEval_smul_tateSeries [T2Space C] (hφ : Continuous φ)
    (hx : ∀ i, IsPowerBounded (x i)) (a : A) (g : tateSeries N A) :
    weightedEval φ x (↑(a • g) : MvPowerSeries (Fin N) A) =
      φ a * weightedEval φ x (g : MvPowerSeries (Fin N) A) := by
  have hb := (isWeightBounded_one_weight_iff_forall_isPowerBounded φ x).mpr hx
  rw [← coe_weightedEvalHom isWeightFamily_one_weight hφ.continuousAt hb, Algebra.smul_def,
    map_mul, coe_weightedEvalHom, coe_weightedEvalHom, tateSeries.coe_algebraMap, weightedEval_C]

end Coefficients

/-- Morphisms of Huber pairs commute with the evaluation of restricted series at integral elements:
if `(B, B⁺)` is a complete Huber pair over `(A, A⁺)`, `g : (B, B⁺) → (C, C⁺)` is a morphism to a
Hausdorff one and `x` is a tuple in `B⁺`, then applying `g` to the value at `x` of a restricted
series over `A` gives its value at the image of `x`. -/
theorem Pair.Hom.map_weightedEval_tateSeries
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B] [CompleteSpace B]
    {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C] [T2Space C]
    {S : Pair A} {T : Pair B} {U : Pair C} (g : T.Hom U) (f : S.Hom T) {N : ℕ} {x : Fin N → B}
    (hx : ∀ i, x i ∈ T.plus) (F : tateSeries N A) :
    g.toRingHom (weightedEval f.toRingHom x (F : MvPowerSeries (Fin N) A)) =
      weightedEval (g.comp f).toRingHom (fun i ↦ g.toRingHom (x i))
        (F : MvPowerSeries (Fin N) A) := by
  rw [Pair.Hom.toRingHom_comp]
  exact map_weightedEval_tateSeries_comp f.continuous_toRingHom g.continuous_toRingHom
    (fun i ↦ T.isRingOfIntegralElements.isPowerBounded_of_mem (hx i)) F

end TauCeti.Huber

end
