/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.RationalPreBloch
public import TauCeti.RingTheory.PolylogLieCoalgebra.RawSymbol

/-!
# The raw weight-three cobracket

Goncharov and Rudenko define the cobracket of their weight-three symbols on the raw symbol module
`Raw₃(F)` of a field `F`, before imposing any relation. Its target is `B₂(F) ⊗ U(F)`, where
`B₂(F) = ℚ ⊗ P(F)` is the rational pre-Bloch group, with symbols `[x]₂ = 1 ⊗ [x]` and
`[0]₂ = [1]₂ = 0`, and `U(F) = ℚ ⊗ Fˣ` is the rationalized unit group. On the generators it is

```text
δS₃(x)     = [x]₂ ⊗ x,
δD₂₁(x, y) = [(1−y)/(1−x)]₂ ⊗ (y/x) + [y/x]₂ ⊗ ((1−y)/(1−x)) + [x]₂ ⊗ (1−1/y) + [y]₂ ⊗ (1−1/x),
```

where a product or ratio in the unit slot stands for the signed sum of the vectors
`TauCeti.unitVector` of its factors, the vector of `0` being `0`. So the slot `(1−y)/(1−x)` is
`u(1−y) − u(1−x)`, also when `x = 1` or `y = 1`. A symbol whose argument has a vanishing
denominator is zero, which is what the field division `z / 0 = 0` and `[0]₂ = 0` give. With these
readings the formula needs no separate cases at the degenerate arguments `1`:
`δD₂₁(1, y) = [y]₂ ⊗ (1−y)`, `δD₂₁(x, 1) = [x]₂ ⊗ (1−x)` and `δD₂₁(1, 1) = 0`.

The map kills the symmetry relations `D₂₁(x, y) − D₂₁(y, x)` of the weight-three presentation
`L₃(F)`, because rationally `[z⁻¹]₂ ⊗ c = −[z]₂ ⊗ c`
(`TauCeti.one_tmul_preBlochSymbol_inv_tmul`). Followed by the differential
`B₂(F) ⊗ U(F) → Λ³U(F)`, `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c`, it vanishes on every raw symbol: this is
the identity `δ² = 0` in weight three. That the map also kills the six-point relation `Q₃` and
its specializations, so descends to `L₃(F)`, is a theorem of Goncharov and Rudenko that this file
does not prove.

## Main definitions

* `TauCeti.RawPolylogSymbols.weightThreeCobracket`: the raw cobracket
  `δ : Raw₃(F) → B₂(F) ⊗ U(F)`.

## Main results

* `TauCeti.RawPolylogSymbols.weightThreeCobracket_single` and
  `TauCeti.RawPolylogSymbols.weightThreeCobracket_double`: the values on generators.
* `TauCeti.RawPolylogSymbols.weightThreeCobracket_double_one_left`,
  `TauCeti.RawPolylogSymbols.weightThreeCobracket_double_one_right` and
  `TauCeti.RawPolylogSymbols.weightThreeCobracket_double_one_one`: the values at the degenerate
  arguments `1`.
* `TauCeti.RawPolylogSymbols.weightThreeCobracket_double_comm`: `δD₂₁(y, x) = δD₂₁(x, y)`.
* `TauCeti.RawPolylogSymbols.map_comp_weightThreeCobracket`: the cobracket commutes with the
  maps induced by a field embedding.
* `TauCeti.RawPolylogSymbols.rationalDifferentialWedge_comp_weightThreeCobracket`: `δ² = 0`,
  the cobracket followed by `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c` vanishes.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, item 3, (37)–(38), and §5.1, Definition 5.3, (110).
-/

public section

noncomputable section

open TensorProduct Additive

namespace TauCeti.RawPolylogSymbols

variable {F K : Type*} [Field F] [Field K]

/-- The **raw weight-three cobracket** `δ : Raw₃(F) → B₂(F) ⊗ U(F)` of Goncharov and Rudenko, with
`B₂(F) = ℚ ⊗ P(F)` and `U(F) = ℚ ⊗ Fˣ`. It sends the single symbol `S₃(x)` to `[x]₂ ⊗ x` and
the double symbol `D₂₁(x, y)` to
`[(1−y)/(1−x)]₂ ⊗ (y/x) + [y/x]₂ ⊗ (u(1−y) − u(1−x)) + [x]₂ ⊗ u(1−1/y) + [y]₂ ⊗ u(1−1/x)`,
where `[z]₂ = 1 ⊗ [z]` and `u` is `TauCeti.unitVector`, so `u(0) = 0`. -/
def weightThreeCobracket :
    RawPolylogSymbols F →ₗ[ℚ] (ℚ ⊗[ℤ] preBloch F) ⊗[ℚ] (ℚ ⊗[ℤ] Additive Fˣ) :=
  lift (fun x ↦ ((1 : ℚ) ⊗ₜ preBlochSymbol (x : F)) ⊗ₜ ((1 : ℚ) ⊗ₜ ofMul x)) fun x y ↦
    ((1 : ℚ) ⊗ₜ preBlochSymbol ((1 - (y : F)) / (1 - x))) ⊗ₜ ((1 : ℚ) ⊗ₜ ofMul (y / x)) +
      ((1 : ℚ) ⊗ₜ preBlochSymbol ((y : F) / x)) ⊗ₜ
        (unitVector (1 - (y : F)) - unitVector (1 - (x : F))) +
      ((1 : ℚ) ⊗ₜ preBlochSymbol (x : F)) ⊗ₜ unitVector (1 - (y : F)⁻¹) +
      ((1 : ℚ) ⊗ₜ preBlochSymbol (y : F)) ⊗ₜ unitVector (1 - (x : F)⁻¹)

@[simp]
theorem weightThreeCobracket_single (x : Fˣ) :
    weightThreeCobracket (single x) =
      ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol (x : F)) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] ofMul x) :=
  lift_single _ _ _

@[simp]
theorem weightThreeCobracket_double (x y : Fˣ) :
    weightThreeCobracket (double x y) =
      ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol ((1 - (y : F)) / (1 - x))) ⊗ₜ[ℚ]
          ((1 : ℚ) ⊗ₜ[ℤ] ofMul (y / x)) +
        ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol ((y : F) / x)) ⊗ₜ[ℚ]
          (unitVector (1 - (y : F)) - unitVector (1 - (x : F))) +
        ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol (x : F)) ⊗ₜ[ℚ] unitVector (1 - (y : F)⁻¹) +
        ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol (y : F)) ⊗ₜ[ℚ] unitVector (1 - (x : F)⁻¹) :=
  lift_double _ _ _ _

/-- The cobracket at the degenerate first argument `1`: `δD₂₁(1, y) = [y]₂ ⊗ u(1−y)`. -/
theorem weightThreeCobracket_double_one_left (y : Fˣ) :
    weightThreeCobracket (double 1 y) =
      ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol (y : F)) ⊗ₜ[ℚ] unitVector (1 - (y : F)) := by
  simp

/-- The cobracket at the degenerate second argument `1`: `δD₂₁(x, 1) = [x]₂ ⊗ u(1−x)`. The
formula gives `−[1/x]₂ ⊗ u(1−x)`, which is the same by inversion. -/
theorem weightThreeCobracket_double_one_right (x : Fˣ) :
    weightThreeCobracket (double x 1) =
      ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol (x : F)) ⊗ₜ[ℚ] unitVector (1 - (x : F)) := by
  simp [one_tmul_preBlochSymbol_inv_tmul, tmul_neg]

/-- The cobracket vanishes on `D₂₁(1, 1)`. -/
theorem weightThreeCobracket_double_one_one : weightThreeCobracket (double (1 : Fˣ) 1) = 0 := by
  simp

/-- The cobracket is symmetric on double symbols, `δD₂₁(y, x) = δD₂₁(x, y)`, so it kills the
symmetry relations `D₂₁(x, y) − D₂₁(y, x)` of `L₃(F)`. -/
theorem weightThreeCobracket_double_comm (x y : Fˣ) :
    weightThreeCobracket (double y x) = weightThreeCobracket (double x y) := by
  have h₁ : (1 - (x : F)) / (1 - y) = ((1 - (y : F)) / (1 - x))⁻¹ := (inv_div _ _).symm
  have h₂ : (x : F) / y = ((y : F) / x)⁻¹ := (inv_div _ _).symm
  rw [weightThreeCobracket_double, weightThreeCobracket_double, h₁, h₂,
    one_tmul_preBlochSymbol_inv_tmul, one_tmul_preBlochSymbol_inv_tmul, ← inv_div y x, ofMul_inv,
    tmul_neg, tmul_neg, ← neg_sub (unitVector (1 - (y : F))), tmul_neg]
  abel

/-- **Functoriality.** The cobracket commutes with the maps induced by a field embedding
`f : F →+* K` on the raw symbols, on `B₂` and on `U`. -/
theorem map_comp_weightThreeCobracket (f : F →+* K) :
    TensorProduct.map ((preBloch.map f).toIntLinearMap.baseChange ℚ)
        ((MonoidHom.toAdditive (Units.map (f : F →* K))).toIntLinearMap.baseChange ℚ) ∘ₗ
        weightThreeCobracket =
      weightThreeCobracket ∘ₗ map (f : F →* K) := by
  refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
  simp [map_sub]

open ExteriorAlgebra in
/-- In the exterior algebra, the five-letter identity behind `δ² = 0` on a double symbol: with
`A = u(1−x)`, `B = u(1−y)`, `C = u(x−y)`, `U = u(x)` and `V = u(y)`, the four terms of
`(δ ⊗ id)δD₂₁(x, y)` wedged into `Λ³U` cancel. -/
private theorem ι_mul_ι_mul_ι_add_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (A B C U V : M) :
    ι ℚ (C - A) * ι ℚ (B - A) * ι ℚ (V - U) + ι ℚ (C - U) * ι ℚ (V - U) * ι ℚ (B - A) +
      ι ℚ A * ι ℚ U * ι ℚ (B - V) + ι ℚ B * ι ℚ V * ι ℚ (A - U) = 0 := by
  -- Expand, then sort every product of three letters into the order `A < B < C < U < V`.
  have sw (p q : M) : ι ℚ q * ι ℚ p = -(ι ℚ p * ι ℚ q) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap q p)
  have sw' (p q : M) (w) : ι ℚ q * (ι ℚ p * w) = -(ι ℚ p * (ι ℚ q * w)) := by
    rw [← mul_assoc, sw, neg_mul, mul_assoc]
  simp only [map_sub, sub_mul, mul_sub, mul_assoc, ι_sq_zero, sub_zero,
    sw B A, sw U A, sw V A, sw U B, sw V B, sw U C, sw V C, sw V U,
    sw' U B, sw' V B, sw' U C, sw' V C, sw' V U, neg_mul, mul_neg, neg_neg]
  abel

open ExteriorAlgebra in
/-- **`δ² = 0` in weight three.** The raw cobracket followed by the differential
`B₂(F) ⊗ U(F) → Λ³U(F)`, `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c`
(`TauCeti.preBloch.rationalDifferentialWedge`), vanishes on every raw symbol, the degenerate
arguments included. -/
theorem rationalDifferentialWedge_comp_weightThreeCobracket :
    preBloch.rationalDifferentialWedge F ∘ₗ weightThreeCobracket = 0 := by
  -- Compute in the exterior algebra, where `[z]₂ ⊗ c` goes to `u(1−z) * u(z) * c`.
  have hw (z : F) (c : ℚ ⊗[ℤ] Additive Fˣ) :
      (preBloch.rationalDifferentialWedge F (((1 : ℚ) ⊗ₜ preBlochSymbol z) ⊗ₜ c) :
        ExteriorAlgebra ℚ (ℚ ⊗[ℤ] Additive Fˣ)) =
        ι ℚ (unitVector (1 - z)) * ι ℚ (unitVector z) * ι ℚ c := by
    simp [ιMulti_apply, mul_assoc]
  refine hom_ext (fun x ↦ Subtype.ext ?_) fun x y ↦ Subtype.ext ?_
  · simp [hw, ← unitVector_coe, mul_assoc]
  -- Write every term through the letters `A = u(1−x)`, `B = u(1−y)`, `C = u(x−y)`, `U = u(x)`
  -- and `V = u(y)`; the two products of letters hold also at the degenerate arguments.
  have hx0 : (x : F) ≠ 0 := x.ne_zero
  have hy0 : (y : F) ≠ 0 := y.ne_zero
  have hb : ι ℚ (unitVector (1 - (y : F) / x)) * ι ℚ (unitVector (y : F) - unitVector (x : F)) =
      ι ℚ (unitVector ((x : F) - y) - unitVector (x : F)) *
        ι ℚ (unitVector (y : F) - unitVector (x : F)) := by
    rcases eq_or_ne (x : F) y with hxy | hxy
    · simp [hxy]
    rw [show 1 - (y : F) / x = (x - y) / x by field_simp, unitVector_div (sub_ne_zero.2 hxy) hx0]
  have ha : ι ℚ (unitVector (1 - (1 - (y : F)) / (1 - x))) *
        ι ℚ (unitVector ((1 - (y : F)) / (1 - x))) =
      ι ℚ (unitVector ((x : F) - y) - unitVector (1 - (x : F))) *
        ι ℚ (unitVector (1 - (y : F)) - unitVector (1 - (x : F))) := by
    rcases eq_or_ne (x : F) 1 with hx1 | hx1
    · simp [hx1]
    have hx1' : 1 - (x : F) ≠ 0 := sub_ne_zero.2 hx1.symm
    rcases eq_or_ne (y : F) 1 with hy1 | hy1
    · have hneg : unitVector ((x : F) - 1) = unitVector (1 - (x : F)) := by
        rw [← neg_sub, unitVector_neg]
      simp [hy1, hneg]
    rcases eq_or_ne (x : F) y with hxy | hxy
    · simp [hxy, div_self (hxy ▸ hx1')]
    rw [show 1 - (1 - (y : F)) / (1 - x) = -(x - y) / (1 - x) by field_simp; ring,
      unitVector_div (neg_ne_zero.2 (sub_ne_zero.2 hxy)) hx1', unitVector_neg,
      unitVector_div (sub_ne_zero.2 hy1.symm) hx1']
  simp only [LinearMap.comp_apply, weightThreeCobracket_double, map_add, Submodule.coe_add, hw,
    LinearMap.zero_apply, ZeroMemClass.coe_zero, ← unitVector_coe,
    Units.val_div_eq_div_val, unitVector_div hy0 hx0, ha, hb, unitVector_one_sub_inv]
  exact ι_mul_ι_mul_ι_add_eq_zero (unitVector (1 - (x : F))) (unitVector (1 - (y : F)))
    (unitVector ((x : F) - y)) (unitVector (x : F)) (unitVector (y : F))

end TauCeti.RawPolylogSymbols
