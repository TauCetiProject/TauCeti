/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.ToAdditive

/-!
# Normalized `ℤᵐ⁰`-valued, `ℤ`-valued, and `ℝ`-valued valuations of a discrete valuation

For a rank-one discrete valuation `v : Valuation R Γ` with value-group generator
`γ = IsRankOneDiscrete.generator v < 1`, transporting `v.restrict` along
`IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v` gives a `ℤᵐ⁰`-valued valuation
`v.discreteNormalization` equivalent to `v`, sending `γ ^ m` to `WithZero.exp (-m)`. Passing to
additive notation yields `v.intAddVal : AddValuation R (WithTop ℤ)` (value `1` on uniformizers) and
`v.normalizedRealAddVal : AddValuation R (WithTop ℝ)`. Unlike the `-Real.log (v.norm x)`
valuation `Valuation.realAddVal` attached to a choice of `Valuation.RankLeOne v`, the latter is
normalized by giving uniformizers the value `1`.

## Main definitions

* `Valuation.discreteNormalization`: the canonical `ℤᵐ⁰`-valued normalization attached to `v`.
* `Valuation.intAddVal`: the normalized additive valuation `AddValuation R (WithTop ℤ)`.
* `Valuation.normalizedRealAddVal`: the normalized real additive valuation
  `AddValuation R (WithTop ℝ)`.
* `Valuation.normalizedValuation`: the normalized valuation on units, as a homomorphism
  `Rˣ →* Multiplicative ℤ`.
* `Valuation.integerEquivDiscreteNormalization`,
  `Valuation.residueFieldDiscreteNormalizationEquiv` and
  `Valuation.unitsIntegerEquivDiscreteNormalization`: on a field, the comparison of the ring of
  integers `v.integer`, its residue field and its unit group with those of the valuation ring of
  `v.discreteNormalization`.

## Main results

* `Valuation.isRankOneDiscrete_discreteNormalization`, `Valuation.compatible_discreteNormalization`,
  and `Valuation.IsEquiv.{valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀,
  discreteNormalization_eq, intAddVal_eq, normalizedRealAddVal_eq, normalizedValuation_eq}`:
  discreteness, `ValuativeRel` compatibility, and equivalence invariance on any ring.
* `Valuation.ord_discreteNormalization_pos_iff` and
  `Valuation.ord_discreteNormalization_eq_of_valuation_eq`: order comparisons.
* `Valuation.discreteNormalization_eq_exp_neg_iff`, `Valuation.intAddVal_eq_coe_iff`,
  `Valuation.normalizedRealAddVal_eq_intCast_iff`, `Valuation.isUniformizer_iff_intAddVal_eq_one`,
  and `Valuation.isUniformizer_iff_normalizedRealAddVal_eq_one`: characterizations by generator
  powers and uniformizers.
* `Valuation.normalizedValuation_eq_one_iff` and `Valuation.normalizedValuation_eq_ofAdd_one_iff`:
  the normalized valuation of a unit is `0` exactly if its valuation is `1`, and is `1` exactly if
  it is a uniformizer.
* `Valuation.discreteNormalization_surjective`, `Valuation.intAddVal_surjective` and
  `Valuation.normalizedValuation_surjective`: surjectivity on division rings.
* `Valuation.forall_eq_one_or_exists_surjective_isEquiv`: a valuation of a division ring with
  cyclic value group is trivial or equivalent to a valuation onto `ℤᵐ⁰`.
* `Valuation.inv_zpow_ceil_mul_mem_integer_iff_le_normalizedRealAddVal`: on a division ring,
  left multiplication by the inverse of a ceiling power of a uniformizer tests a real lower bound
  on the normalized valuation.
* `Valuation.exists_ord_discreteNormalization_eq_one`: on a field, some unit has order one.
* `Valuation.henselianRing_discreteNormalization`,
  `Valuation.finite_residueField_discreteNormalization`,
  `Valuation.natCard_residueField_discreteNormalization` and
  `Valuation.natCast_residueField_discreteNormalization_ne_zero_iff`: transfer of properties of the
  valuation ring and the residue field from `v` to `v.discreteNormalization`.
* `Valuation.residueFieldDiscreteNormalizationEquiv_residue` and
  `Valuation.unitsMap_residueFieldDiscreteNormalizationEquiv`: the comparisons of the rings, their
  residue fields and their unit groups commute with reduction.
* `Valuation.Integers.intAddVal_algebraMap_eq_map_addVal` and
  `Valuation.intAddVal_coe_valuationSubring`: compatibility with `IsDiscreteValuationRing.addVal`.
* `AddValuation.exists_int_of_algebraMap_eq_map_addVal`: a real additive valuation on the fraction
  field of a discrete valuation ring `R` that restricts to `IsDiscreteValuationRing.addVal R` takes
  integer values away from `0`.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter I, §1.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §3.
-/

public section

open scoped WithZero
open MonoidWithZeroHom

namespace Valuation

section Ring

variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) [hv : v.IsRankOneDiscrete]

/-- The canonical `ℤᵐ⁰`-valued normalization attached to a rank-one discrete valuation `v`: it sends
an element of value `(IsRankOneDiscrete.generator v) ^ m` to `WithZero.exp (-m)`. -/
noncomputable def discreteNormalization : Valuation R ℤᵐ⁰ :=
  v.restrict.map (.ofClass (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v))

/-- The normalized integer additive valuation attached to `v`, with value `1` on uniformizers. -/
noncomputable def intAddVal : AddValuation R (WithTop ℤ) := v.discreteNormalization.addVal

/-- The normalized real additive valuation attached to `v`, obtained by casting `v.intAddVal`. -/
noncomputable def normalizedRealAddVal : AddValuation R (WithTop ℝ) :=
  v.intAddVal.map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h }
    rfl

/-- The defining formula of `Valuation.discreteNormalization`. -/
theorem discreteNormalization_def :
    v.discreteNormalization =
      v.restrict.map (.ofClass (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)) := (rfl)

/-- Pointwise evaluation of `Valuation.discreteNormalization`. -/
theorem discreteNormalization_apply (x : R) :
    v.discreteNormalization x =
      IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v (v.restrict x) := (rfl)

/-- The defining formula of `Valuation.intAddVal`. -/
theorem intAddVal_def : v.intAddVal = v.discreteNormalization.addVal := (rfl)

/-- Pointwise evaluation of `Valuation.intAddVal` as the negative logarithm of
`v.discreteNormalization`. -/
theorem intAddVal_apply (x : R) : v.intAddVal x = WithZero.negLog (v.discreteNormalization x) :=
  v.discreteNormalization.addVal_apply x

/-- The defining formula of `Valuation.normalizedRealAddVal`. -/
theorem normalizedRealAddVal_def :
    v.normalizedRealAddVal =
      v.intAddVal.map
        { (Int.castAddHom ℝ).withTopMap with
          monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h }
        rfl := (rfl)

/-- `v.normalizedRealAddVal` agrees pointwise with `v.intAddVal` cast from `ℤ` to `ℝ`. -/
theorem normalizedRealAddVal_eq_map (x : R) : v.normalizedRealAddVal x =
    (v.intAddVal x).map ((↑) : ℤ → ℝ) := (rfl)

/-- The discrete normalization of `v` is equivalent to `v`. -/
theorem isEquiv_discreteNormalization : v.discreteNormalization.IsEquiv v :=
  (isEquiv_map_self_of_strictMono _
    (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v).injective).trans
    v.isEquiv_restrict.symm

/-- `v.discreteNormalization` is rank-one discrete. -/
instance isRankOneDiscrete_discreteNormalization : v.discreteNormalization.IsRankOneDiscrete :=
  .of_isEquiv v.isEquiv_discreteNormalization.symm

/-- Compatibility with `ValuativeRel R` passes from `v` to `v.discreteNormalization`. -/
instance compatible_discreteNormalization [ValuativeRel R] [v.Compatible] :
    v.discreteNormalization.Compatible :=
  v.isEquiv_discreteNormalization.symm.compatible

/-- `v.discreteNormalization` vanishes on the same elements as `v`. -/
@[simp]
theorem discreteNormalization_eq_zero_iff {x : R} : v.discreteNormalization x = 0 ↔ v x = 0 :=
  v.isEquiv_discreteNormalization.eq_zero

/-- `v.discreteNormalization` induces the same preorder as `v`. -/
theorem discreteNormalization_le_discreteNormalization_iff {x y : R} :
    v.discreteNormalization x ≤ v.discreteNormalization y ↔ v x ≤ v y :=
  v.isEquiv_discreteNormalization x y

/-- `v.discreteNormalization` induces the same strict order as `v`. -/
theorem discreteNormalization_lt_discreteNormalization_iff {x y : R} :
    v.discreteNormalization x < v.discreteNormalization y ↔ v x < v y :=
  v.isEquiv_discreteNormalization.lt_iff_lt

/-- `v.discreteNormalization x ≤ 1` is equivalent to `v x ≤ 1`. -/
@[simp]
theorem discreteNormalization_le_one_iff {x : R} : v.discreteNormalization x ≤ 1 ↔ v x ≤ 1 :=
  v.isEquiv_discreteNormalization.le_one_iff_le_one

/-- `v.discreteNormalization x < 1` is equivalent to `v x < 1`. -/
@[simp]
theorem discreteNormalization_lt_one_iff {x : R} : v.discreteNormalization x < 1 ↔ v x < 1 :=
  v.isEquiv_discreteNormalization.lt_one_iff_lt_one

/-- `v.discreteNormalization x = 1` is equivalent to `v x = 1`. -/
@[simp]
theorem discreteNormalization_eq_one_iff {x : R} : v.discreteNormalization x = 1 ↔ v x = 1 :=
  v.isEquiv_discreteNormalization.eq_one_iff_eq_one

/-- Outside its support, an element has positive normalized order exactly when its valuation
is less than one. -/
theorem ord_discreteNormalization_pos_iff {x : R} (hx : v x ≠ 0) :
    0 < ord v.discreteNormalization x ↔ v x < 1 := by
  rw [← ord_one v.discreteNormalization,
    ord_lt_ord_iff_valuation_gt v.discreteNormalization (f := 1) (g := x) (by simp)
      (v.discreteNormalization_eq_zero_iff.not.mpr hx), map_one,
    v.discreteNormalization_lt_one_iff]

/-- Elements with equal valuation have equal normalized order. This also covers elements in
the support, where the order is defined to be zero. -/
theorem ord_discreteNormalization_eq_of_valuation_eq {x y : R} (h : v x = v y) :
    ord v.discreteNormalization x = ord v.discreteNormalization y := by
  rw [ord_def, ord_def, v.isEquiv_discreteNormalization.eq_iff.mpr h]

/-- `v.discreteNormalization` takes the value `WithZero.exp (-m)` exactly on the elements of value
`γ ^ m`, where `γ < 1` generates `v.valueGroup`. -/
theorem discreteNormalization_eq_exp_neg_iff {x : R} {m : ℤ} :
    v.discreteNormalization x = WithZero.exp (-m) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [discreteNormalization_apply,
    ← IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow v m,
    (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v).injective.eq_iff,
    ← ValueGroup₀.embedding_inj, v.embedding_restrict, map_zpow₀,
    IsRankOneDiscrete.embedding_generator']

/-- Outside the valuation support, `ord v.discreteNormalization x = m` means `v x = γ ^ m`. -/
theorem ord_discreteNormalization_eq_iff {x : R} (hx : v x ≠ 0) {m : ℤ} :
    ord v.discreteNormalization x = m ↔ v x = (hv.generator : Γ) ^ m := by
  rw [ord_eq_iff_valuation_eq_exp_neg v.discreteNormalization
      (v.discreteNormalization_eq_zero_iff.not.mpr hx),
    discreteNormalization_eq_exp_neg_iff]

/-- **The normalized valuation on units** of a rank-one discrete valuation `v` on a ring `R`, as a
homomorphism from `Rˣ` to `ℤ`. It has the value `1` at the units which are uniformizers. -/
noncomputable def normalizedValuation : Rˣ →* Multiplicative ℤ :=
  v.discreteNormalization.powChar (.ofAdd (-1))

/-- The normalized valuation of a unit is its order for `v.discreteNormalization`. -/
@[simp]
theorem toAdd_normalizedValuation_apply (u : Rˣ) :
    (v.normalizedValuation u).toAdd = ord v.discreteNormalization (u : R) := by
  simp [normalizedValuation, ord_def]

/-- The normalized valuation of a unit is `0` exactly when its valuation is `1`. -/
@[simp]
theorem normalizedValuation_eq_one_iff {u : Rˣ} : v.normalizedValuation u = 1 ↔ v (u : R) = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_normalizedValuation_apply, toAdd_one,
    ord_discreteNormalization_eq_iff v (u.isUnit.map v).ne_zero, zpow_zero]

/-- `v.intAddVal` takes the value `⊤` exactly on the valuation support of `v`. -/
@[simp]
theorem intAddVal_eq_top_iff {x : R} : v.intAddVal x = ⊤ ↔ v x = 0 := by
  rw [intAddVal_apply, WithZero.negLog_eq_top, discreteNormalization_eq_zero_iff]

/-- **Characteristic equation of `v.intAddVal`**: `v.intAddVal x = m` if and only if
`v x = γ ^ m`, where `γ < 1` generates `v.valueGroup`. -/
theorem intAddVal_eq_coe_iff {x : R} {m : ℤ} :
    v.intAddVal x = (m : WithTop ℤ) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [intAddVal_def, addVal_eq_coe, discreteNormalization_eq_exp_neg_iff]

/-- Outside the valuation support, `v.intAddVal x` is `ord v.discreteNormalization x`. -/
theorem intAddVal_of_map_ne_zero {x : R} (hx : v x ≠ 0) :
    v.intAddVal x = (ord v.discreteNormalization x : WithTop ℤ) :=
  v.intAddVal_eq_coe_iff.mpr ((v.ord_discreteNormalization_eq_iff hx).mp rfl)

/-- Outside the valuation support, `v.intAddVal` takes an integer value. -/
theorem exists_int_intAddVal {x : R} (hx : v x ≠ 0) :
    ∃ m : ℤ, v.intAddVal x = (m : WithTop ℤ) :=
  ⟨ord v.discreteNormalization x, v.intAddVal_of_map_ne_zero hx⟩

/-- `v.intAddVal` reverses the preorder of `v`. -/
theorem intAddVal_le_intAddVal_iff {x y : R} : v.intAddVal x ≤ v.intAddVal y ↔ v y ≤ v x := by
  rw [intAddVal_apply, intAddVal_apply, WithZero.negLog_le_negLog,
    discreteNormalization_le_discreteNormalization_iff]

/-- `v.intAddVal` reverses the strict order of `v`. -/
theorem intAddVal_lt_intAddVal_iff {x y : R} : v.intAddVal x < v.intAddVal y ↔ v y < v x := by
  rw [← not_le, intAddVal_le_intAddVal_iff, not_le]

/-- `v.intAddVal` vanishes exactly on the elements of valuation `1`. -/
@[simp]
theorem intAddVal_eq_zero_iff {x : R} : v.intAddVal x = 0 ↔ v x = 1 := by
  simpa using v.intAddVal_eq_coe_iff (x := x) (m := 0)

/-- `v.intAddVal x` is nonnegative exactly when `v x ≤ 1`. -/
@[simp]
theorem intAddVal_nonneg_iff {x : R} : 0 ≤ v.intAddVal x ↔ v x ≤ 1 := by
  rw [← AddValuation.map_one v.intAddVal, intAddVal_le_intAddVal_iff, v.map_one]

/-- `v.intAddVal x` is positive exactly when `v x < 1`. -/
@[simp]
theorem intAddVal_pos_iff {x : R} : 0 < v.intAddVal x ↔ v x < 1 := by
  rw [← AddValuation.map_one v.intAddVal, intAddVal_lt_intAddVal_iff, v.map_one]

/-- `v.normalizedRealAddVal` takes the value `⊤` exactly on the valuation support of `v`. -/
@[simp]
theorem normalizedRealAddVal_eq_top_iff {x : R} : v.normalizedRealAddVal x = ⊤ ↔ v x = 0 := by
  rw [normalizedRealAddVal_eq_map, WithTop.map_eq_top_iff, intAddVal_eq_top_iff]

/-- **Characteristic equation of `v.normalizedRealAddVal`** on integer values. -/
theorem normalizedRealAddVal_eq_intCast_iff {x : R} {m : ℤ} :
    v.normalizedRealAddVal x = ((m : ℝ) : WithTop ℝ) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [normalizedRealAddVal_eq_map, ← v.intAddVal_eq_coe_iff]
  cases v.intAddVal x <;> simp

/-- Outside the valuation support, `v.normalizedRealAddVal x` is
`(ord v.discreteNormalization x : ℝ)`. -/
theorem normalizedRealAddVal_of_map_ne_zero {x : R} (hx : v x ≠ 0) :
    v.normalizedRealAddVal x = ((ord v.discreteNormalization x : ℝ) : WithTop ℝ) := by
  rw [normalizedRealAddVal_eq_map, v.intAddVal_of_map_ne_zero hx, WithTop.map_coe]

/-- Outside the valuation support, `v.normalizedRealAddVal` takes an integer value. -/
theorem exists_int_normalizedRealAddVal {x : R} (hx : v x ≠ 0) :
    ∃ m : ℤ, v.normalizedRealAddVal x = ((m : ℝ) : WithTop ℝ) :=
  ⟨ord v.discreteNormalization x, v.normalizedRealAddVal_of_map_ne_zero hx⟩

/-- `v.normalizedRealAddVal` reverses the preorder of `v`. -/
theorem normalizedRealAddVal_le_normalizedRealAddVal_iff
    {x y : R} : v.normalizedRealAddVal x ≤ v.normalizedRealAddVal y ↔ v y ≤ v x := by
  rw [normalizedRealAddVal_eq_map, normalizedRealAddVal_eq_map,
    (Int.cast_strictMono (R := ℝ)).withTop_map.le_iff_le, intAddVal_le_intAddVal_iff]

/-- `v.normalizedRealAddVal` reverses the strict order of `v`. -/
theorem normalizedRealAddVal_lt_normalizedRealAddVal_iff
    {x y : R} : v.normalizedRealAddVal x < v.normalizedRealAddVal y ↔ v y < v x := by
  rw [← not_le, normalizedRealAddVal_le_normalizedRealAddVal_iff, not_le]

/-- `v.normalizedRealAddVal` vanishes exactly on the elements of valuation `1`. -/
@[simp]
theorem normalizedRealAddVal_eq_zero_iff {x : R} : v.normalizedRealAddVal x = 0 ↔ v x = 1 := by
  simpa using v.normalizedRealAddVal_eq_intCast_iff (x := x) (m := 0)

/-- `v.normalizedRealAddVal x` is nonnegative exactly when `v x ≤ 1`. -/
@[simp]
theorem normalizedRealAddVal_nonneg_iff {x : R} : 0 ≤ v.normalizedRealAddVal x ↔ v x ≤ 1 := by
  rw [← AddValuation.map_one v.normalizedRealAddVal,
    normalizedRealAddVal_le_normalizedRealAddVal_iff, v.map_one]

/-- `v.normalizedRealAddVal x` is positive exactly when `v x < 1`. -/
@[simp]
theorem normalizedRealAddVal_pos_iff {x : R} : 0 < v.normalizedRealAddVal x ↔ v x < 1 := by
  rw [← AddValuation.map_one v.normalizedRealAddVal,
    normalizedRealAddVal_lt_normalizedRealAddVal_iff, v.map_one]

section Uniformizer

variable {v} {π : R}

/-- Uniformizers of `v` are precisely the elements of `v.discreteNormalization` value
`WithZero.exp (-1)`. -/
theorem isUniformizer_iff_discreteNormalization_eq_exp_neg_one :
    v.IsUniformizer π ↔ v.discreteNormalization π = WithZero.exp (-1) := by
  rw [IsUniformizer.iff, v.discreteNormalization_eq_exp_neg_iff, zpow_one]

/-- A uniformizer of `v` has `v.discreteNormalization` value `WithZero.exp (-1)`. -/
@[simp]
theorem IsUniformizer.discreteNormalization_eq_exp_neg_one (hπ : v.IsUniformizer π) :
    v.discreteNormalization π = WithZero.exp (-1) :=
  isUniformizer_iff_discreteNormalization_eq_exp_neg_one.mp hπ

/-- A uniformizer of `v` has order `1` for `v.discreteNormalization`. -/
@[simp]
theorem IsUniformizer.ord_discreteNormalization (hπ : v.IsUniformizer π) :
    ord v.discreteNormalization π = 1 := by
  rw [ord_def, hπ.discreteNormalization_eq_exp_neg_one, WithZero.log_exp, neg_neg]

/-- Uniformizers of `v` are precisely the elements of normalized integer additive valuation `1`. -/
theorem isUniformizer_iff_intAddVal_eq_one : v.IsUniformizer π ↔ v.intAddVal π = 1 := by
  simpa [IsUniformizer.iff] using (v.intAddVal_eq_coe_iff (x := π) (m := 1)).symm

/-- A uniformizer of `v` has normalized integer additive valuation `1`. -/
@[simp]
theorem IsUniformizer.intAddVal_eq_one (hπ : v.IsUniformizer π) : v.intAddVal π = 1 :=
  isUniformizer_iff_intAddVal_eq_one.mp hπ

/-- Measured against a uniformizer `π`, `v.intAddVal x = m` means `v x = v π ^ m`. -/
theorem IsUniformizer.intAddVal_eq_coe_iff (hπ : v.IsUniformizer π) {x : R} {m : ℤ} :
    v.intAddVal x = (m : WithTop ℤ) ↔ v x = v π ^ m := by
  rw [v.intAddVal_eq_coe_iff, hπ.val]

/-- Uniformizers of `v` are precisely the elements of normalized real additive valuation `1`. -/
theorem isUniformizer_iff_normalizedRealAddVal_eq_one : v.IsUniformizer π ↔
    v.normalizedRealAddVal π = 1 := by
  simpa [IsUniformizer.iff] using (v.normalizedRealAddVal_eq_intCast_iff (x := π) (m := 1)).symm

/-- A uniformizer of `v` has normalized real additive valuation `1`. -/
@[simp]
theorem IsUniformizer.normalizedRealAddVal_eq_one
    (hπ : v.IsUniformizer π) : v.normalizedRealAddVal π = 1 :=
  isUniformizer_iff_normalizedRealAddVal_eq_one.mp hπ

/-- The normalized valuation of a unit is `1` exactly when it is a uniformizer. -/
theorem normalizedValuation_eq_ofAdd_one_iff {u : Rˣ} :
    v.normalizedValuation u = .ofAdd 1 ↔ v.IsUniformizer (u : R) := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_normalizedValuation_apply, toAdd_ofAdd,
    ord_discreteNormalization_eq_iff v (u.isUnit.map v).ne_zero, zpow_one, IsUniformizer.iff]

end Uniformizer

section IsEquiv

variable {Γ₁ Γ₂ : Type*}
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- **Equivalent rank-one discrete valuations identify their `ValueGroup₀` isomorphisms with
`ℤᵐ⁰`** along `IsEquiv.orderMonoidIso₀`. -/
theorem IsEquiv.valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀
    {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [hv₁ : v₁.IsRankOneDiscrete] [hv₂ : v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂)
    (g : v₁.ValueGroup₀) :
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v₂ (h.orderMonoidIso₀ g) =
      IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v₁ g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hg
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hv₁.generator'_zpowers_eq_top.ge (Subgroup.mem_top u))
  have hgen : h.orderMonoidIso hv₁.generator' = hv₂.generator' := by
    rw [LinearOrderedCommGroup.genLTOne_unique _ hv₁.generator'_lt_one
      hv₁.generator'_zpowers_eq_top, LinearOrderedCommGroup.genLTOne_unique _
      hv₂.generator'_lt_one hv₂.generator'_zpowers_eq_top]
    exact h.orderMonoidIso.map_genLTOne'
  rw [← hk, WithZero.coe_zpow, map_zpow₀, h.orderMonoidIso₀_coe, hgen,
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow,
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow]

/-- **Equivalent rank-one discrete valuations on a ring have equal `discreteNormalization`.** -/
theorem IsEquiv.discreteNormalization_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.discreteNormalization = v₂.discreteNormalization := by
  ext x
  rw [discreteNormalization_apply, discreteNormalization_apply, ← h.orderMonoidIso₀_spec x,
    h.valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀]

/-- **Equivalent rank-one discrete valuations on a ring have equal `intAddVal`.** -/
theorem IsEquiv.intAddVal_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.intAddVal = v₂.intAddVal := by
  rw [intAddVal_def, intAddVal_def, h.discreteNormalization_eq]

/-- **Equivalent rank-one discrete valuations on a ring have equal `normalizedRealAddVal`.** -/
theorem IsEquiv.normalizedRealAddVal_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.normalizedRealAddVal = v₂.normalizedRealAddVal := by
  rw [normalizedRealAddVal_def, normalizedRealAddVal_def, h.intAddVal_eq]

/-- **Equivalent rank-one discrete valuations on a ring have equal `normalizedValuation`.** -/
theorem IsEquiv.normalizedValuation_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.normalizedValuation = v₂.normalizedValuation := by
  rw [normalizedValuation, normalizedValuation, h.discreteNormalization_eq]

end IsEquiv

section SurjectiveWithZeroMulInt

/-- A surjective `ℤᵐ⁰`-valued discrete valuation equals its own `discreteNormalization`. -/
@[simp]
theorem discreteNormalization_eq_self_of_surjective {u : Valuation R ℤᵐ⁰} [u.IsRankOneDiscrete]
    (hu : Function.Surjective u) : u.discreteNormalization = u :=
  Valuation.ext fun x ↦
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hu x

/-- The normalized integer additive valuation of a surjective `ℤᵐ⁰`-valued valuation is `u.addVal`.
-/
@[simp]
theorem intAddVal_eq_addVal_of_surjective {u : Valuation R ℤᵐ⁰} [u.IsRankOneDiscrete]
    (hu : Function.Surjective u) : u.intAddVal = u.addVal := by
  rw [intAddVal_def, discreteNormalization_eq_self_of_surjective hu]

end SurjectiveWithZeroMulInt

end Ring

section DivisionRing

variable {F Γ : Type*} [DivisionRing F] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ) [v.IsRankOneDiscrete]

/-- On a division ring, `v.discreteNormalization` is surjective onto `ℤᵐ⁰`. -/
theorem discreteNormalization_surjective : Function.Surjective v.discreteNormalization :=
  (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v).surjective.comp
    (ValueGroup₀.restrict₀_surjective (f := (v : F →*₀ Γ)))

omit [v.IsRankOneDiscrete] in
/-- A valuation of a division ring with cyclic value group, for instance one with values in `ℤᵐ⁰`,
is trivial or equivalent to a valuation onto `ℤᵐ⁰`. -/
theorem forall_eq_one_or_exists_surjective_isEquiv [IsCyclic v.valueGroup] :
    (∀ x, x ≠ 0 → v x = 1) ∨ ∃ w : Valuation F ℤᵐ⁰, Function.Surjective w ∧ v.IsEquiv w := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  push Not at h
  obtain ⟨x, hx, hx1⟩ := h
  have : v.IsNontrivial := ⟨x, v.ne_zero_iff.2 hx, hx1⟩
  have : v.IsRankOneDiscrete := .mk' v
  exact ⟨v.discreteNormalization, v.discreteNormalization_surjective,
    v.isEquiv_discreteNormalization.symm⟩

/-- On a division ring, the normalized valuation on units is surjective. -/
theorem normalizedValuation_surjective : Function.Surjective v.normalizedValuation := fun m ↦ by
  obtain ⟨x, hx⟩ := v.discreteNormalization_surjective (WithZero.exp (-m.toAdd))
  have hx0 : x ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by rw [← hx, h, map_zero])
  refine ⟨Units.mk0 x hx0, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_normalizedValuation_apply, Units.val_mk0, ord_def, hx, WithZero.log_exp, neg_neg]

/-- On a division ring, `v.intAddVal` is surjective onto `WithTop ℤ`. -/
theorem intAddVal_surjective : Function.Surjective v.intAddVal := by
  have hcomp : (v.intAddVal : F → WithTop ℤ) =
      WithZero.orderAddIsoWithTop ℤ ∘ OrderDual.toDual ∘ Additive.ofMul ∘ v.discreteNormalization :=
    funext fun x ↦ (v.intAddVal_apply x).trans (WithZero.orderAddIsoWithTop_apply _).symm
  rw [hcomp]
  exact (WithZero.orderAddIsoWithTop ℤ).surjective.comp <|
    OrderDual.toDual.surjective.comp <|
      Additive.ofMul.surjective.comp v.discreteNormalization_surjective

/-- On a division ring, `v.intAddVal x` equals `ord v.discreteNormalization x` for every nonzero
`x`. -/
theorem intAddVal_of_ne_zero {x : F} (hx : x ≠ 0) :
    v.intAddVal x = (ord v.discreteNormalization x : WithTop ℤ) :=
  v.intAddVal_of_map_ne_zero (v.ne_zero_iff.mpr hx)

/-- On a division ring, `v.normalizedRealAddVal x` equals `(ord v.discreteNormalization x : ℝ)` for
`x ≠ 0`.
-/
theorem normalizedRealAddVal_of_ne_zero {x : F} (hx : x ≠ 0) :
    v.normalizedRealAddVal x = ((ord v.discreteNormalization x : ℝ) : WithTop ℝ) :=
  v.normalizedRealAddVal_of_map_ne_zero (v.ne_zero_iff.mpr hx)

/-- For a uniformizer `π` of a rank-one discrete valuation `v` on a division ring, the product
`(π ^ ⌈s⌉)⁻¹ * a` is integral exactly when the normalized real additive valuation of `a` is at
least `s`. -/
theorem inv_zpow_ceil_mul_mem_integer_iff_le_normalizedRealAddVal
    {π : F} (hπ : v.IsUniformizer π) (a : F) (s : ℝ) :
    (π ^ ⌈s⌉)⁻¹ * a ∈ v.integer ↔ (s : WithTop ℝ) ≤ v.normalizedRealAddVal a := by
  have hpow : v.normalizedRealAddVal (π ^ ⌈s⌉) = ((⌈s⌉ : ℝ) : WithTop ℝ) := by
    rw [v.normalizedRealAddVal_eq_intCast_iff, map_zpow₀, hπ.val]
  rw [v.mem_integer_iff, map_mul, map_inv₀,
    inv_mul_le_one₀ (v.pos_iff.mpr (zpow_ne_zero _ hπ.ne_zero))]
  rw [← v.normalizedRealAddVal_le_normalizedRealAddVal_iff, hpow]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [v.normalizedRealAddVal_of_ne_zero ha, WithTop.coe_le_coe, WithTop.coe_le_coe,
    Int.cast_le, Int.ceil_le]

end DivisionRing

section Field

variable {K R Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [hv : v.IsRankOneDiscrete]

/-- `v.discreteNormalization` has the same valuation subring as `v`. -/
@[simp]
theorem valuationSubring_discreteNormalization :
    v.discreteNormalization.valuationSubring = v.valuationSubring :=
  (isEquiv_iff_valuationSubring _ _).mp v.isEquiv_discreteNormalization

/-- If the valuation ring of `v` is henselian, so is that of `v.discreteNormalization`. -/
instance henselianRing_discreteNormalization
    [HenselianRing v.valuationSubring (IsLocalRing.maximalIdeal v.valuationSubring)] :
    HenselianRing v.discreteNormalization.valuationSubring
      (IsLocalRing.maximalIdeal v.discreteNormalization.valuationSubring) := by
  rwa [valuationSubring_discreteNormalization]

/-- If the residue field of `v` is finite, so is that of `v.discreteNormalization`. -/
instance finite_residueField_discreteNormalization
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    Finite (IsLocalRing.ResidueField v.discreteNormalization.valuationSubring) := by
  rwa [valuationSubring_discreteNormalization]

/-- The residue fields of `v.discreteNormalization` and `v` have the same cardinality. -/
theorem natCard_residueField_discreteNormalization :
    Nat.card (IsLocalRing.ResidueField v.discreteNormalization.valuationSubring) =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) := by
  rw [valuationSubring_discreteNormalization]

/-- A natural number is nonzero in the residue field of `v.discreteNormalization` exactly when it is
nonzero in that of `v`. -/
theorem natCast_residueField_discreteNormalization_ne_zero_iff {m : ℕ} :
    (m : IsLocalRing.ResidueField v.discreteNormalization.valuationSubring) ≠ 0 ↔
      (m : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
  rw [valuationSubring_discreteNormalization]

/-- The ring of integers of `v` and the valuation ring of `v.discreteNormalization` have the same
elements, so they are isomorphic. -/
noncomputable def integerEquivDiscreteNormalization :
    v.integer ≃+* v.discreteNormalization.valuationSubring :=
  (RingEquiv.refl K).restrict v.integer v.discreteNormalization.valuationSubring fun x ↦ by
    rw [valuationSubring_discreteNormalization, mem_valuationSubring_iff, RingEquiv.refl_apply,
      mem_integer_iff]

/-- `v.integerEquivDiscreteNormalization` does not change the underlying element of `K`. -/
@[simp]
theorem coe_integerEquivDiscreteNormalization (x : v.integer) :
    (v.integerEquivDiscreteNormalization x : K) = x :=
  (rfl)

/-- The inverse of `v.integerEquivDiscreteNormalization` does not change the underlying element of
`K`. -/
@[simp]
theorem coe_integerEquivDiscreteNormalization_symm
    (x : v.discreteNormalization.valuationSubring) :
    (v.integerEquivDiscreteNormalization.symm x : K) = x := by
  rw [← coe_integerEquivDiscreteNormalization, RingEquiv.apply_symm_apply]

/-- The residue field of the valuation ring of `v.discreteNormalization` is that of the ring of
integers of `v`. -/
noncomputable def residueFieldDiscreteNormalizationEquiv :
    IsLocalRing.ResidueField v.discreteNormalization.valuationSubring ≃+*
      IsLocalRing.ResidueField v.integer :=
  IsLocalRing.ResidueField.mapEquiv v.integerEquivDiscreteNormalization.symm

/-- `v.residueFieldDiscreteNormalizationEquiv` is compatible with reduction. -/
@[simp]
theorem residueFieldDiscreteNormalizationEquiv_residue
    (x : v.discreteNormalization.valuationSubring) :
    v.residueFieldDiscreteNormalizationEquiv (IsLocalRing.residue _ x) =
      IsLocalRing.residue v.integer (v.integerEquivDiscreteNormalization.symm x) := by
  rw [residueFieldDiscreteNormalizationEquiv, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue, RingHom.coe_coe]

/-- The inverse of `v.residueFieldDiscreteNormalizationEquiv` is compatible with reduction. -/
@[simp]
theorem residueFieldDiscreteNormalizationEquiv_symm_residue (x : v.integer) :
    v.residueFieldDiscreteNormalizationEquiv.symm (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (v.integerEquivDiscreteNormalization x) := by
  rw [RingEquiv.symm_apply_eq, residueFieldDiscreteNormalizationEquiv_residue,
    RingEquiv.symm_apply_apply]

/-- The units of the ring of integers of `v` are the unit group of the valuation ring of
`v.discreteNormalization`. -/
noncomputable def unitsIntegerEquivDiscreteNormalization :
    v.integerˣ ≃* v.discreteNormalization.valuationSubring.unitGroup :=
  (Units.mapEquiv v.integerEquivDiscreteNormalization.toMulEquiv).trans
    v.discreteNormalization.valuationSubring.unitGroupMulEquiv.symm

/-- `v.unitsIntegerEquivDiscreteNormalization` does not change the underlying unit of `K`. -/
@[simp]
theorem coe_unitsIntegerEquivDiscreteNormalization (u : v.integerˣ) :
    (v.unitsIntegerEquivDiscreteNormalization u : Kˣ) =
      Units.map (algebraMap v.integer K : v.integer →* K) u := by
  ext
  simp [unitsIntegerEquivDiscreteNormalization, Algebra.algebraMap_ofSubsemiring_apply]

/-- The inverse of `v.unitsIntegerEquivDiscreteNormalization` does not change the underlying unit of
`K`. -/
@[simp]
theorem unitsMap_unitsIntegerEquivDiscreteNormalization_symm
    (u : v.discreteNormalization.valuationSubring.unitGroup) :
    Units.map (algebraMap v.integer K : v.integer →* K)
      (v.unitsIntegerEquivDiscreteNormalization.symm u) = u := by
  rw [← coe_unitsIntegerEquivDiscreteNormalization, MulEquiv.apply_symm_apply]

/-- The residue of a unit of the ring of integers of `v` may be computed in the valuation ring of
`v.discreteNormalization`. -/
@[simp]
theorem unitsMap_residueFieldDiscreteNormalizationEquiv (u : v.integerˣ) :
    Units.map (v.residueFieldDiscreteNormalizationEquiv : _ →* IsLocalRing.ResidueField v.integer)
        (v.discreteNormalization.valuationSubring.unitGroupToResidueFieldUnits
          (v.unitsIntegerEquivDiscreteNormalization u)) =
      Units.map (IsLocalRing.residue v.integer : v.integer →* _) u := by
  ext
  simp [unitsIntegerEquivDiscreteNormalization, ← IsLocalRing.residue_def]

/-- Some unit of `K` has order one for `v.discreteNormalization`: a uniformizer of `v`. -/
theorem exists_ord_discreteNormalization_eq_one :
    ∃ t : Kˣ, ord v.discreteNormalization (t : K) = 1 := by
  obtain ⟨π, hπ⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
  exact ⟨Units.mk0 π hπ.ne_zero, hπ.ord_discreteNormalization⟩

/-- If `R` is a discrete valuation ring of integers for `v`, every irreducible element of `R` maps
to a uniformizer of `v` in `K`. -/
theorem Integers.isUniformizer_algebraMap_of_irreducible [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) {ϖ : R} (hϖ : Irreducible ϖ) :
    v.IsUniformizer (algebraMap R K ϖ) := by
  refine isUniformizer_of_maximalIdeal_eq_span v (r := ⟨algebraMap R K ϖ, hvR.map_le_one ϖ⟩) ?_
  ext x
  obtain ⟨r, hr⟩ := hvR.exists_of_le_one x.property
  rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton,
    (Valuation.valuationSubring.integers v).dvd_iff_le,
    ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, ← hr]
  refine ⟨fun hlt ↦ hvR.dvd_iff_le.mp ?_,
    fun hle ↦ hle.trans_lt (hvR.valuation_irreducible_lt_one hϖ)⟩
  rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
  exact fun hu ↦ hlt.ne (hvR.one_of_isUnit hu)

/-- **Compatibility with `IsDiscreteValuationRing.addVal`.** For any discrete valuation ring `R` of
integers for `v` on `K`, `v.intAddVal` on `algebraMap R K r` agrees with
`IsDiscreteValuationRing.addVal R r` cast from `ℕ` to `ℤ`. -/
theorem Integers.intAddVal_algebraMap_eq_map_addVal [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) (r : R) :
    v.intAddVal (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  simp [IsDiscreteValuationRing.addVal_def' u hϖ n,
    (hvR.isUniformizer_algebraMap_of_irreducible hϖ).intAddVal_eq_one, hvR.one_of_isUnit u.isUnit]

/-- **Compatibility with `IsDiscreteValuationRing.addVal`.** For any discrete valuation ring `R` of
integers for `v` on `K`, `v.normalizedRealAddVal` on `algebraMap R K r` agrees with
`IsDiscreteValuationRing.addVal R r` cast from `ℕ` to `ℝ`. -/
theorem Integers.normalizedRealAddVal_algebraMap_eq_map_addVal [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) (r : R) :
    v.normalizedRealAddVal (algebraMap R K r) =
      (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ) := by
  rw [normalizedRealAddVal_eq_map, hvR.intAddVal_algebraMap_eq_map_addVal]
  exact (WithTop.map_map ((↑) : ℤ → ℝ) ((↑) : ℕ → ℤ) _).trans
    (congrArg (WithTop.map · _) (funext Int.cast_natCast))

/-- On `v.valuationSubring`, `v.intAddVal` is `IsDiscreteValuationRing.addVal` cast to `ℤ`. -/
theorem intAddVal_coe_valuationSubring (x : v.valuationSubring) :
    v.intAddVal (x : K) =
      (IsDiscreteValuationRing.addVal v.valuationSubring x).map ((↑) : ℕ → ℤ) :=
  (Valuation.valuationSubring.integers v).intAddVal_algebraMap_eq_map_addVal x

/-- On `v.valuationSubring`, `v.normalizedRealAddVal` is `IsDiscreteValuationRing.addVal` cast to
`ℝ`. -/
theorem normalizedRealAddVal_coe_valuationSubring (x : v.valuationSubring) :
    v.normalizedRealAddVal (x : K) =
      (IsDiscreteValuationRing.addVal v.valuationSubring x).map ((↑) : ℕ → ℝ) :=
  (Valuation.valuationSubring.integers v).normalizedRealAddVal_algebraMap_eq_map_addVal x

end Field

end Valuation

namespace AddValuation

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A real additive valuation `w` on the fraction field `K` of a discrete valuation ring `R` that
restricts to `IsDiscreteValuationRing.addVal R` takes integer values away from `0`: writing
`x = a / b`, `w x` is the difference of the natural numbers `w a` and `w b`. -/
theorem exists_int_of_algebraMap_eq_map_addVal {w : AddValuation K (WithTop ℝ)}
    (hw : ∀ r : R, w (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ))
    {x : K} (hx : x ≠ 0) : ∃ n : ℤ, w x = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (nonZeroDivisors.ne_zero hb))
  have hsum : w (algebraMap R K a) = w (algebraMap R K a / algebraMap R K b) +
      w (algebraMap R K b) := by
    rw [← AddValuation.map_mul, div_mul_cancel₀ _ hb0]
  rw [hw, hw, ← hm, ← hk, ENat.map_natCast, ENat.map_natCast] at hsum
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr hx : w (algebraMap R K a / algebraMap R K b) ≠ ⊤)
  rw [← ht, ← WithTop.coe_add, WithTop.coe_eq_coe] at hsum
  refine ⟨m - k, ?_⟩
  rw [← ht, WithTop.coe_eq_coe]
  push_cast
  linarith

end AddValuation
