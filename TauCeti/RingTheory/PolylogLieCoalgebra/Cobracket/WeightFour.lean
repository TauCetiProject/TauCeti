/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.GroupWithZero.Units.UnitVector
public import TauCeti.RingTheory.BlochGroup.PreBloch
public import TauCeti.RingTheory.PolylogLieCoalgebra.WeightThree

/-!
# The raw weight-four cobracket

Goncharov and Rudenko define the cobracket of their weight-four symbols on the raw symbol module
`Raw₄(F)` of a field `F`, before imposing any relation. Its target is
`(L₃(F) ⊗ U(F)) ⊕ Λ²B₂(F)`, where `L₃(F)` is the weight-three presentation
`TauCeti.PolylogWeightThree F`, `U(F) = ℚ ⊗ Fˣ` is the rationalized unit group and
`B₂(F) = ℚ ⊗ P(F)` is the rational pre-Bloch group, with symbols `[x]₂ = 1 ⊗ [x]` and
`[0]₂ = [1]₂ = 0`. On the generators it is

```text
δS₄(x)     = S₃(x) ⊗ x,
δD₃₁(x, y) = D₂₁(x, y) ⊗ (x/y) + S₃(x/y) ⊗ ((1−x)/(1−y)) + S₃(x) ⊗ (1−1/y) − S₃(y) ⊗ (1−1/x)
             + [x]₂ ∧ [y]₂,
```

where a product or ratio in the unit slot stands for the signed sum of the vectors
`TauCeti.unitVector` of its factors, the vector of `0` being `0`. So the slot `(1−x)/(1−y)` is
`u(1−x) − u(1−y)`, also when `x = 1` or `y = 1`, and the formula needs no separate cases at the
degenerate arguments `1` (`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double_one_right`,
`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double_one_left`).

The two components are `δ₃₁ : Raw₄(F) → L₃(F) ⊗ U(F)`,
`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne`, and `δ₂₂ : Raw₄(F) → Λ²B₂(F)`,
`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`, which vanishes on single symbols. Both
commute with the maps induced by field embeddings.

The descent of this map to the weight-four presentation `L₄(F)` is a theorem of Goncharov and
Rudenko, proved through cluster polylogarithms on Stasheff polytopes; this file only constructs
the map on raw symbols.

## Main definitions

* `TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne`: the component `δ₃₁` in
  `L₃(F) ⊗ U(F)`.
* `TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`: the component `δ₂₂` in `Λ²B₂(F)`.
* `TauCeti.RawPolylogSymbols.weightFourCobracket`: the raw weight-four cobracket
  `δ = (δ₃₁, δ₂₂)`.

## Main results

* `TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_single`,
  `TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double`,
  `TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_single` and
  `TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_double`: the values on generators.
* `TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double_swap` and
  `TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_double_swap` show that swapping the
  arguments of a double symbol negates both components of its cobracket.
* `TauCeti.RawPolylogSymbols.weightFourCobracket_weightFourReversal` shows that reversal negates
  the raw cobracket. In particular, `δ` vanishes on `S₄(x) + S₄(x⁻¹)` and
  `D₃₁(x, y) + D₃₁(y, x)`.
* `TauCeti.RawPolylogSymbols.weightFourCobracket_double_one_one`: `δD₃₁(1, 1) = 0`.
* `TauCeti.RawPolylogSymbols.map_comp_weightFourCobracket`: the cobracket commutes with the maps
  induced by a field embedding.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, item 3, (37)–(38).
-/

public section

noncomputable section

universe u

open TensorProduct

namespace TauCeti.RawPolylogSymbols

section TwoTwo

variable {F K : Type*} [Field F] [Field K]

/-- The `Λ²B₂` component `δ₂₂ : Raw₄(F) → Λ²B₂(F)` of the raw weight-four cobracket, where
`B₂(F) = ℚ ⊗ P(F)` is the rational pre-Bloch group: it vanishes on single symbols and sends the
double symbol `D₃₁(x, y)` to `[x]₂ ∧ [y]₂`, with `[x]₂ = 1 ⊗ [x]`. -/
def weightFourCobracketTwoTwo : RawPolylogSymbols F →ₗ[ℚ] ⋀[ℚ]^2 (ℚ ⊗[ℤ] preBloch F) :=
  lift 0 fun x y ↦
    exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ preBlochSymbol (x : F), (1 : ℚ) ⊗ₜ preBlochSymbol (y : F)]

@[simp]
theorem weightFourCobracketTwoTwo_single (x : Fˣ) :
    weightFourCobracketTwoTwo (single x) = 0 := by
  simp [weightFourCobracketTwoTwo, lift_single]

@[simp]
theorem weightFourCobracketTwoTwo_double (x y : Fˣ) :
    weightFourCobracketTwoTwo (double x y) =
      exteriorPower.ιMulti ℚ 2
        ![(1 : ℚ) ⊗ₜ preBlochSymbol (x : F), (1 : ℚ) ⊗ₜ preBlochSymbol (y : F)] :=
  lift_double _ _ _ _

/-- The `Λ²B₂` component is antisymmetric on double symbols, `[y]₂ ∧ [x]₂ = −[x]₂ ∧ [y]₂`, so
`δD₃₁(x, y) + δD₃₁(y, x)` has zero `Λ²B₂` component. -/
theorem weightFourCobracketTwoTwo_double_swap (x y : Fˣ) :
    weightFourCobracketTwoTwo (double y x) = -weightFourCobracketTwoTwo (double x y) := by
  rw [weightFourCobracketTwoTwo_double, weightFourCobracketTwoTwo_double,
    ← AlternatingMap.map_swap _ _ (show (0 : Fin 2) ≠ 1 by decide)]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Reversal negates the exterior-square component of the raw weight-four cobracket. -/
@[simp]
theorem weightFourCobracketTwoTwo_weightFourReversal (s : RawPolylogSymbols F) :
    weightFourCobracketTwoTwo (weightFourReversal s) = -weightFourCobracketTwoTwo s := by
  have h : weightFourCobracketTwoTwo ∘ₗ weightFourReversal =
      -(weightFourCobracketTwoTwo (F := F)) := by
    refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
    rw [LinearMap.comp_apply, weightFourReversal_double, LinearMap.neg_apply,
      weightFourCobracketTwoTwo_double_swap x y]
  exact LinearMap.congr_fun h s

/-- The `Λ²B₂` component vanishes on the diagonal double symbols `D₃₁(x, x)`. -/
@[simp high]
theorem weightFourCobracketTwoTwo_double_self (x : Fˣ) :
    weightFourCobracketTwoTwo (double x x) = 0 := by
  rw [weightFourCobracketTwoTwo_double]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)

/-- The `Λ²B₂` component commutes with the maps induced by a field embedding `f : F →+* K` on the
raw symbols and on `Λ²B₂`. -/
theorem map_comp_weightFourCobracketTwoTwo (f : F →+* K) :
    exteriorPower.map 2 (LinearMap.baseChange ℚ (preBloch.map f).toIntLinearMap) ∘ₗ
        weightFourCobracketTwoTwo =
      weightFourCobracketTwoTwo ∘ₗ map (f : F →* K) := by
  refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
  simp only [LinearMap.comp_apply, weightFourCobracketTwoTwo_double, map_double,
    exteriorPower.map_apply_ιMulti]
  congr 1
  ext i
  fin_cases i <;> simp

end TwoTwo

section ThreeOne

variable {F K : Type u} [Field F] [Field K]

/-- The `L₃ ⊗ U` component `δ₃₁ : Raw₄(F) → L₃(F) ⊗ U(F)` of the raw weight-four cobracket, with
`U(F) = ℚ ⊗ Fˣ`. It sends the single symbol `S₄(x)` to `S₃(x) ⊗ x` and the double symbol
`D₃₁(x, y)` to
`D₂₁(x, y) ⊗ (x/y) + S₃(x/y) ⊗ (u(1−x) − u(1−y)) + S₃(x) ⊗ u(1−1/y) − S₃(y) ⊗ u(1−1/x)`,
where `u` is `TauCeti.unitVector`, so `u(0) = 0`. -/
def weightFourCobracketThreeOne :
    RawPolylogSymbols F →ₗ[ℚ] PolylogWeightThree F ⊗[ℚ] (ℚ ⊗[ℤ] Additive Fˣ) :=
  lift (fun x ↦ PolylogPresentation.single x ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul x)) fun x y ↦
    PolylogPresentation.double x y ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul (x / y)) +
      PolylogPresentation.single (x / y) ⊗ₜ (unitVector (1 - (x : F)) - unitVector (1 - (y : F))) +
      PolylogPresentation.single x ⊗ₜ unitVector (1 - (y : F)⁻¹) -
      PolylogPresentation.single y ⊗ₜ unitVector (1 - (x : F)⁻¹)

@[simp]
theorem weightFourCobracketThreeOne_single (x : Fˣ) :
    weightFourCobracketThreeOne (single x) =
      (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul x) :=
  lift_single _ _ _

@[simp]
theorem weightFourCobracketThreeOne_double (x y : Fˣ) :
    weightFourCobracketThreeOne (double x y) =
      (PolylogPresentation.double x y : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul (x / y)) +
        (PolylogPresentation.single (x / y) : PolylogWeightThree F) ⊗ₜ
          (unitVector (1 - (x : F)) - unitVector (1 - (y : F))) +
        (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)⁻¹) -
        (PolylogPresentation.single y : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)⁻¹) :=
  lift_double _ _ _ _

/-- The tensor component of the raw cobracket is antisymmetric on double symbols,
also when an argument is one. -/
theorem weightFourCobracketThreeOne_double_swap (x y : Fˣ) :
    weightFourCobracketThreeOne (double y x) = -weightFourCobracketThreeOne (double x y) := by
  simp only [weightFourCobracketThreeOne_double, PolylogWeightThree.double_comm y x,
    ← inv_div x y, PolylogWeightThree.single_inv, ofMul_inv,
    ← neg_sub (unitVector (1 - (x : F))) (unitVector (1 - (y : F))), tmul_neg]
  abel

/-- Reversal negates the tensor component of the raw weight-four cobracket. -/
@[simp]
theorem weightFourCobracketThreeOne_weightFourReversal (s : RawPolylogSymbols F) :
    weightFourCobracketThreeOne (weightFourReversal s) = -weightFourCobracketThreeOne s := by
  have h : weightFourCobracketThreeOne ∘ₗ weightFourReversal =
      -(weightFourCobracketThreeOne (F := F)) := by
    refine hom_ext (fun x ↦ by simp [tmul_neg]) fun x y ↦ ?_
    rw [LinearMap.comp_apply, weightFourReversal_double, LinearMap.neg_apply,
      weightFourCobracketThreeOne_double_swap x y]
  exact LinearMap.congr_fun h s

/-- The `L₃ ⊗ U` component at the degenerate second argument `1`:
`δ₃₁D₃₁(x, 1) = D₂₁(x, 1) ⊗ x + S₃(x) ⊗ u(1−x) − S₃(1) ⊗ u(1−1/x)`. -/
theorem weightFourCobracketThreeOne_double_one_right (x : Fˣ) :
    weightFourCobracketThreeOne (double x 1) =
      (PolylogPresentation.double x 1 : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul x) +
        (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)) -
        (PolylogPresentation.single 1 : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)⁻¹) := by
  simp

/-- The `L₃ ⊗ U` component at the degenerate first argument `1`:
`δ₃₁D₃₁(1, y) = −D₂₁(1, y) ⊗ y − S₃(1/y) ⊗ u(1−y) + S₃(1) ⊗ u(1−1/y)`. -/
theorem weightFourCobracketThreeOne_double_one_left (y : Fˣ) :
    weightFourCobracketThreeOne (double 1 y) =
      -(PolylogPresentation.double 1 y : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul y) -
        (PolylogPresentation.single y⁻¹ : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)) +
        (PolylogPresentation.single 1 : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)⁻¹) := by
  simp only [weightFourCobracketThreeOne_double, one_div, ofMul_inv, tmul_neg, Units.val_one,
    sub_self, unitVector_zero, zero_sub, inv_one, tmul_zero, sub_zero]
  abel

/-- The `L₃ ⊗ U` component commutes with the maps induced by a field embedding `f : F →+* K` on
the raw symbols, on `L₃` (`TauCeti.PolylogPresentation.map`) and on `U`. -/
theorem map_comp_weightFourCobracketThreeOne (f : F →+* K) :
    TensorProduct.map (PolylogPresentation.map
          map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f)
        (LinearMap.baseChange ℚ (MonoidHom.toAdditive (Units.map (f : F →* K))).toIntLinearMap) ∘ₗ
        weightFourCobracketThreeOne =
      weightFourCobracketThreeOne ∘ₗ map (f : F →* K) := by
  refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
  simp [map_sub]

end ThreeOne

variable {F K : Type u} [Field F] [Field K]

/-- The **raw weight-four cobracket** `δ : Raw₄(F) → (L₃(F) ⊗ U(F)) ⊕ Λ²B₂(F)` of Goncharov and
Rudenko, with components `TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne` and
`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`:
`δS₄(x) = S₃(x) ⊗ x` and
`δD₃₁(x, y) = D₂₁(x, y) ⊗ (x/y) + S₃(x/y) ⊗ ((1−x)/(1−y)) + S₃(x) ⊗ (1−1/y) − S₃(y) ⊗ (1−1/x)
+ [x]₂ ∧ [y]₂`. -/
def weightFourCobracket :
    RawPolylogSymbols F →ₗ[ℚ]
      (PolylogWeightThree F ⊗[ℚ] (ℚ ⊗[ℤ] Additive Fˣ)) × ⋀[ℚ]^2 (ℚ ⊗[ℤ] preBloch F) :=
  weightFourCobracketThreeOne.prod weightFourCobracketTwoTwo

@[simp]
theorem weightFourCobracket_apply (s : RawPolylogSymbols F) :
    weightFourCobracket s = (weightFourCobracketThreeOne s, weightFourCobracketTwoTwo s) :=
  (rfl)

/-- The raw weight-four cobracket vanishes on `D₃₁(1, 1)`. -/
theorem weightFourCobracket_double_one_one :
    weightFourCobracket (double (1 : Fˣ) 1) = 0 := by
  simp

/-- Reversal negates the raw cobracket. Equivalently the cobracket vanishes on every
inversion pair of single symbols and every symmetric pair of double symbols. -/
theorem weightFourCobracket_weightFourReversal (s : RawPolylogSymbols F) :
    weightFourCobracket (weightFourReversal s) = -weightFourCobracket s := by
  simp only [weightFourCobracket_apply, weightFourCobracketThreeOne_weightFourReversal,
    weightFourCobracketTwoTwo_weightFourReversal, Prod.neg_mk]

/-- **Functoriality.** The raw weight-four cobracket commutes with the maps induced by a field
embedding `f : F →+* K`, in both components. -/
theorem map_comp_weightFourCobracket (f : F →+* K) :
    LinearMap.prodMap
        (TensorProduct.map (PolylogPresentation.map
          map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f)
          (LinearMap.baseChange ℚ (MonoidHom.toAdditive (Units.map (f : F →* K))).toIntLinearMap))
        (exteriorPower.map 2 (LinearMap.baseChange ℚ (preBloch.map f).toIntLinearMap)) ∘ₗ
        weightFourCobracket =
      weightFourCobracket ∘ₗ map (f : F →* K) := by
  simp only [weightFourCobracket, LinearMap.prodMap_comp_prod, LinearMap.prod_comp,
    map_comp_weightFourCobracketThreeOne, map_comp_weightFourCobracketTwoTwo]

end TauCeti.RawPolylogSymbols
