/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Units of quotient rings

Two facts about the units of `R ⧸ I`: when a unit whose value is the class of an element `α : R` is
trivial, and the Chinese remainder theorem for the units modulo a product `K = I * J` of two coprime
ideals. The equation `K = I * J` is a hypothesis, so that the results apply to an ideal that is only
propositionally a product, such as the finite part of a modulus of a number field.

## Main definitions

* `Ideal.unitsQuotientMulEquivProd`: the equivalence `(R ⧸ K)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ` for coprime
  ideals `I` and `J` of a commutative ring and `K = I * J`; its components are the two reductions.
* `Ideal.extendUnit`: the homomorphism `(R ⧸ I)ˣ →* (R ⧸ K)ˣ` that extends a unit modulo `I` by one
  modulo `J`.

## Main results

* `Ideal.Quotient.units_eq_one_iff_sub_one_mem`: a unit whose value is the class of `α` is trivial
  exactly when `α - 1 ∈ I`.
* `Ideal.mk_eq_unitsQuotientMulEquivProd_symm_iff` and `Ideal.mk_eq_extendUnit_iff`: the elements of
  `R` that represent a unit given by its two reductions are the solutions of two congruences.
* `Ideal.units_map_factor_extendUnit`: extension by one commutes with reduction to larger ideals.
-/

public section

namespace Ideal

/-- A unit of `R ⧸ I` whose value is the class of `α` is trivial exactly when `α - 1 ∈ I`. -/
theorem Quotient.units_eq_one_iff_sub_one_mem {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    {a : (R ⧸ I)ˣ} {α : R} (ha : (a : R ⧸ I) = Quotient.mk I α) : a = 1 ↔ α - 1 ∈ I := by
  simp [Units.ext_iff, ha, Quotient.mk_eq_one_iff_sub_mem]

variable {R : Type*} [CommRing R] {I J K : Ideal R}

/-- **The Chinese remainder theorem for unit groups.** For coprime ideals `I` and `J`, the units
modulo `K = I * J` are the pairs of a unit modulo `I` and a unit modulo `J`. -/
noncomputable def unitsQuotientMulEquivProd (hK : K = I * J) (h : IsCoprime I J) :
    (R ⧸ K)ˣ ≃* (R ⧸ I)ˣ × (R ⧸ J)ˣ :=
  (Units.mapEquiv (quotEquivOfEq hK).toMulEquiv).trans
    ((Units.mapEquiv (quotientMulEquivQuotientProd I J h).toMulEquiv).trans MulEquiv.prodUnits)

/-- The first component of the Chinese remainder equivalence on units is reduction modulo `I`. -/
@[simp]
theorem unitsQuotientMulEquivProd_fst (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ K)ˣ) :
    (unitsQuotientMulEquivProd hK h u).1 =
      Units.map (Quotient.factor (hK.trans_le mul_le_left) : R ⧸ K →* R ⧸ I) u := by
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (u : R ⧸ K)
  exact Units.ext <| by
    simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits, ← hx, quotEquivOfEq_mk]

/-- The second component of the Chinese remainder equivalence on units is reduction modulo `J`. -/
@[simp]
theorem unitsQuotientMulEquivProd_snd (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ K)ˣ) :
    (unitsQuotientMulEquivProd hK h u).2 =
      Units.map (Quotient.factor (hK.trans_le mul_le_right) : R ⧸ K →* R ⧸ J) u := by
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (u : R ⧸ K)
  exact Units.ext <| by
    simp [unitsQuotientMulEquivProd, MulEquiv.prodUnits, ← hx, quotEquivOfEq_mk]

/-- An element of `R` represents the unit modulo `K = I * J` with components `x` exactly when it
represents `x.1` modulo `I` and `x.2` modulo `J`. -/
theorem mk_eq_unitsQuotientMulEquivProd_symm_iff (hK : K = I * J) (h : IsCoprime I J)
    (x : (R ⧸ I)ˣ × (R ⧸ J)ˣ) (a : R) :
    Quotient.mk K a = ((unitsQuotientMulEquivProd hK h).symm x : (R ⧸ K)ˣ) ↔
      Quotient.mk I a = x.1 ∧ Quotient.mk J a = x.2 := by
  obtain ⟨v, rfl⟩ := (unitsQuotientMulEquivProd hK h).surjective x
  obtain ⟨y, hy⟩ := Quotient.mk_surjective (v : R ⧸ K)
  -- Both sides are congruences between `a` and the representative `y` of the unit.
  simp only [MulEquiv.symm_apply_apply, unitsQuotientMulEquivProd_fst,
    unitsQuotientMulEquivProd_snd, Units.coe_map, MonoidHom.coe_ofClass, ← hy, Quotient.factor_mk,
    Quotient.eq]
  -- Two elements agree modulo `I * J = I ⊓ J` exactly when they agree modulo `I` and modulo `J`.
  rw [hK, mul_eq_inf_of_isCoprime h, mem_inf]

/-- Extend a unit modulo `I` by one modulo a coprime ideal `J`, to a unit modulo `K = I * J`. -/
noncomputable def extendUnit (hK : K = I * J) (h : IsCoprime I J) : (R ⧸ I)ˣ →* (R ⧸ K)ˣ :=
  (unitsQuotientMulEquivProd hK h).symm.toMonoidHom.comp (MonoidHom.inl _ _)

/-- Extension by one is the inverse of the Chinese remainder equivalence on the pairs `(u, 1)`. -/
theorem extendUnit_apply (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ I)ˣ) :
    extendUnit hK h u = (unitsQuotientMulEquivProd hK h).symm (u, 1) :=
  (rfl)

/-- The two reductions characterise extension by one. -/
theorem eq_extendUnit_iff (hK : K = I * J) (h : IsCoprime I J) {a : (R ⧸ K)ˣ} {u : (R ⧸ I)ˣ} :
    a = extendUnit hK h u ↔
      Units.map (Quotient.factor (hK.trans_le mul_le_left) : R ⧸ K →* R ⧸ I) a = u ∧
        Units.map (Quotient.factor (hK.trans_le mul_le_right) : R ⧸ K →* R ⧸ J) a = 1 := by
  simp [extendUnit_apply, MulEquiv.eq_symm_apply, Prod.ext_iff]

/-- The extension of `u` by one reduces to `u` modulo `I`. -/
@[simp]
theorem units_map_factor_extendUnit_left (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ I)ˣ) :
    Units.map (Quotient.factor (hK.trans_le mul_le_left) : R ⧸ K →* R ⧸ I) (extendUnit hK h u) =
      u :=
  ((eq_extendUnit_iff hK h).mp rfl).1

/-- The extension of `u` by one reduces to one modulo `J`. -/
@[simp]
theorem units_map_factor_extendUnit_right (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ I)ˣ) :
    Units.map (Quotient.factor (hK.trans_le mul_le_right) : R ⧸ K →* R ⧸ J) (extendUnit hK h u) =
      1 :=
  ((eq_extendUnit_iff hK h).mp rfl).2

/-- Extension by one is injective, since reduction modulo `I` recovers the unit. -/
theorem extendUnit_injective (hK : K = I * J) (h : IsCoprime I J) :
    Function.Injective (extendUnit hK h) :=
  Function.LeftInverse.injective (units_map_factor_extendUnit_left hK h)

/-- An element of `R` represents the extension of `u` by one exactly when it represents `u` modulo
`I` and one modulo `J`. -/
theorem mk_eq_extendUnit_iff (hK : K = I * J) (h : IsCoprime I J) (u : (R ⧸ I)ˣ) (a : R) :
    Quotient.mk K a = (extendUnit hK h u : (R ⧸ K)ˣ) ↔
      Quotient.mk I a = u ∧ Quotient.mk J a = 1 := by
  rw [extendUnit_apply, mk_eq_unitsQuotientMulEquivProd_symm_iff, Units.val_one]

/-- Extension by one commutes with reduction from `K' = I' * J'` to `K = I * J` when `I' ≤ I` and
`J' ≤ J`. -/
theorem units_map_factor_extendUnit {I' J' K' : Ideal R} (hK' : K' = I' * J')
    (h' : IsCoprime I' J') (hK : K = I * J) (h : IsCoprime I J) (hKK : K' ≤ K) (hI : I' ≤ I)
    (hJ : J' ≤ J) (u : (R ⧸ I')ˣ) :
    Units.map (Quotient.factor hKK : R ⧸ K' →* R ⧸ K) (extendUnit hK' h' u) =
      extendUnit hK h (Units.map (Quotient.factor hI : R ⧸ I' →* R ⧸ I) u) := by
  -- A representative `y` of the extension of `u` represents `u` modulo `I'` and one modulo `J'`, so
  -- it also represents the reduction of `u` modulo `I` and one modulo `J`.
  obtain ⟨y, hy⟩ := Quotient.mk_surjective (extendUnit hK' h' u : R ⧸ K')
  obtain ⟨hyI, hyJ⟩ := (mk_eq_extendUnit_iff hK' h' u y).mp hy
  have hyJ₁ : Quotient.mk J y = 1 := by
    simpa only [Quotient.factor_mk, map_one] using congrArg (Quotient.factor hJ) hyJ
  refine Units.ext ?_
  simp only [Units.coe_map, MonoidHom.coe_ofClass, ← hy, Quotient.factor_mk]
  exact (mk_eq_extendUnit_iff hK h _ y).mpr ⟨by simp [← hyI], hyJ₁⟩

end Ideal
