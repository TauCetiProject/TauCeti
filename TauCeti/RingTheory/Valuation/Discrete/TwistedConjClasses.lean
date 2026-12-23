/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.RingTheory.Valuation.Discrete.AddVal

/-!
# Twisted conjugacy classes of units and valuations

Let `L` be a field with a valuation `v`, and let `σ` be a multiplicative endomorphism of `L` that
preserves `v`. Two units `a` and `b` of `L` are `σ`-conjugate when `a = x b σ(x)⁻¹` for some `x`,
and then they have the same valuation. Suppose that every `u ∈ L` of valuation `1` has the form
`σ(z) / z`. Then the converse holds: the valuation classifies the `σ`-conjugacy classes of `Lˣ`. If
`v` is discrete of rank one, the classes are in bijection with `ℤ`.

## Main definitions

* `Valuation.twistedConjClassesEquivInt`: the bijection from the `σ`-conjugacy classes of `Lˣ` to
  `ℤ` given by the normalized valuation.

## Main results

* `Valuation.mk_unitsMap_eq_mk_iff`: two elements of `Lˣ` are `σ`-conjugate if and only if they have
  the same valuation.
* `Valuation.twistedConjClassesEquivInt_symm_apply`: the class that corresponds to `m` is the class
  of `ϖ ^ m`, for every uniformizer `ϖ`.
-/

public section
noncomputable section

open MonoidHom

namespace Valuation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
  {σ : L →* L}

/-- **The valuation classifies `σ`-conjugacy classes.** Let `σ` preserve the valuation `v`, and
suppose that for every `u` with `v u = 1` the equation `σ z = u z` has a nonzero solution. Then two
elements of `Lˣ` are conjugate under `b ↦ x b σ(x)⁻¹` if and only if they have the same
valuation. -/
theorem mk_unitsMap_eq_mk_iff (hv : ∀ x, v (σ x) = v x)
    (hu : ∀ u : L, v u = 1 → ∃ z : L, z ≠ 0 ∧ σ z = u * z) {a b : Lˣ} :
    TwistedConjClasses.mk (Units.map σ) a = TwistedConjClasses.mk (Units.map σ) b ↔
      v a = v b := by
  rw [TwistedConjClasses.mk_eq_mk_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := v.ne_zero_iff.2 x.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, map_mul, map_inv₀, hv]
    rw [mul_right_comm, mul_inv_cancel₀ hx, one_mul]
  · intro h
    have ha := a.ne_zero
    have hb := b.ne_zero
    -- The quotient `b / a` has valuation `1`, so it is `σ(z) / z`.
    obtain ⟨z, hz0, hσz⟩ := hu ((b : L) * (a : L)⁻¹)
      (by rw [map_mul, map_inv₀, h, mul_inv_cancel₀ (v.ne_zero_iff.2 hb)])
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0, hσz]
    field_simp

variable [v.IsRankOneDiscrete]

/-- The normalized order of a discrete valuation takes every integer value on units. -/
private theorem ord_units_surjective :
    Function.Surjective fun b : Lˣ ↦ v.discreteNormalization.ord (b : L) := by
  intro m
  obtain ⟨x, hx⟩ := v.intAddVal_surjective (m : WithTop ℤ)
  have hx0 : v x ≠ 0 := fun h ↦ WithTop.coe_ne_top (hx.symm.trans (v.intAddVal_eq_top_iff.2 h))
  exact ⟨Units.mk0 x (v.ne_zero_iff.1 hx0),
    WithTop.coe_injective ((v.intAddVal_of_map_ne_zero hx0).symm.trans hx)⟩

/-- **The `σ`-conjugacy classes of `Lˣ` for a discrete valuation.** Let `σ` preserve the discrete
valuation `v` of rank one, and suppose that for every `u` with `v u = 1` the equation `σ z = u z`
has a nonzero solution. The normalized valuation, with value `1` on uniformizers, identifies the
`σ`-conjugacy classes of `Lˣ` with the integers. -/
def twistedConjClassesEquivInt (hv : ∀ x, v (σ x) = v x)
    (hu : ∀ u : L, v u = 1 → ∃ z : L, z ≠ 0 ∧ σ z = u * z) :
    (Units.map σ).TwistedConjClasses ≃ ℤ :=
  (Quotient.congrRight fun a b ↦ by
    rw [← Quotient.eq, TwistedConjClasses.quotientMk_eq_mk, TwistedConjClasses.quotientMk_eq_mk,
      mk_unitsMap_eq_mk_iff hv hu, Setoid.ker_def, v.ord_discreteNormalization_eq_ord_iff
        (v.ne_zero_iff.2 a.ne_zero) (v.ne_zero_iff.2 b.ne_zero)]).trans
    (Setoid.quotientKerEquivOfSurjective _ (ord_units_surjective (v := v)))

variable (hv : ∀ x, v (σ x) = v x) (hu : ∀ u : L, v u = 1 → ∃ z : L, z ≠ 0 ∧ σ z = u * z)

/-- The integer attached to the class of `b` is the normalized order of `b`. -/
@[simp]
theorem twistedConjClassesEquivInt_mk (b : Lˣ) :
    twistedConjClassesEquivInt hv hu (TwistedConjClasses.mk _ b) =
      v.discreteNormalization.ord (b : L) := by
  rw [← TwistedConjClasses.quotientMk_eq_mk, twistedConjClassesEquivInt]
  rfl

/-- The integer attached to the class of `b` is the normalized valuation of `b`, as an equality in
`WithTop ℤ`. -/
theorem coe_twistedConjClassesEquivInt_mk (b : Lˣ) :
    (twistedConjClassesEquivInt hv hu (TwistedConjClasses.mk _ b) : WithTop ℤ) =
      v.intAddVal (b : L) := by
  rw [twistedConjClassesEquivInt_mk, v.intAddVal_of_map_ne_zero (v.ne_zero_iff.2 b.ne_zero)]

/-- The class of `a * b` corresponds to the sum of the integers of the classes of `a` and `b`. -/
theorem twistedConjClassesEquivInt_mk_mul (a b : Lˣ) :
    twistedConjClassesEquivInt hv hu (TwistedConjClasses.mk _ (a * b)) =
      twistedConjClassesEquivInt hv hu (TwistedConjClasses.mk _ a) +
        twistedConjClassesEquivInt hv hu (TwistedConjClasses.mk _ b) :=
  WithTop.coe_injective <| by
    rw [WithTop.coe_add, coe_twistedConjClassesEquivInt_mk, coe_twistedConjClassesEquivInt_mk,
      coe_twistedConjClassesEquivInt_mk, Units.val_mul, AddValuation.map_mul]

/-- The class that corresponds to `m` is the class of `ϖ ^ m`, for every uniformizer `ϖ`. -/
theorem twistedConjClassesEquivInt_symm_apply {ϖ : Lˣ} (hϖ : v.IsUniformizer (ϖ : L)) (m : ℤ) :
    (twistedConjClassesEquivInt hv hu).symm m = TwistedConjClasses.mk _ (ϖ ^ m) := by
  refine (Equiv.symm_apply_eq _).2 (WithTop.coe_injective ?_)
  rw [coe_twistedConjClassesEquivInt_mk, eq_comm, Valuation.intAddVal_eq_coe_iff,
    Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ.val]

end Valuation
