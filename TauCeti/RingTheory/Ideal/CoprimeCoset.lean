/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The elements of one ideal congruent to one modulo another

For ideals `I` and `J` of a commutative ring, the elements of `I` congruent to `1` modulo `J` form
a coset of `I ⊓ J` inside `I`, translated by any one of them.  Such an element exists exactly when
`I` and `J` are coprime, and coprimality also turns `I ⊓ J` into `I * J`.

This is the shape a counting argument wants: the set is a translate of a fixed subgroup, so it can
be enumerated by translating that subgroup once.

## Main results

* `Ideal.isCoprime_iff_exists_mem_and_sub_one_mem`: the set is nonempty exactly when `I`
  and `J` are coprime;
* `Ideal.setOf_mem_and_sub_one_mem_eq_vadd_inf`: the set is a coset of `I ⊓ J`;
* `Ideal.setOf_mem_and_sub_one_mem_eq_vadd_mul`: the same coset written over `I * J`;
* `Ideal.quotientProdMulEquivOfSection`: chosen representatives in `I` of all classes
  modulo `J` identify `I` with the product of `R ⧸ J` and `I * J`.
-/

public section

namespace Ideal

section Ring

variable {R : Type*} [Ring R] {I J : Ideal R}

open Pointwise in
/-- **The set is a coset of `I ⊓ J`.**  The elements of `I` congruent to `1` modulo `J` are a
translate of `I ⊓ J` by any one of them.  Only the additive structure of the ideals is used. -/
theorem setOf_mem_and_sub_one_mem_eq_vadd_inf {ξ : R} (hξI : ξ ∈ I) (hξJ : ξ - 1 ∈ J) :
    {x : R | x ∈ I ∧ x - 1 ∈ J} = ξ +ᵥ ((I ⊓ J : Ideal R) : Set R) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    SetLike.mem_coe, mem_inf]
  -- `x - ξ` lies in `I` iff `x` does; as `(x - 1) - (ξ - 1)`, it lies in `J` iff `x - 1` does
  rw [I.sub_mem_iff_left hξI, ← sub_sub_sub_cancel_right x ξ 1, J.sub_mem_iff_left hξJ]

end Ring

section CommRing

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- **Coprimality is the existence of an element of `I` congruent to one modulo `J`.**  Writing
`1` as a sum of an element of each ideal is the same data as such an element. -/
theorem isCoprime_iff_exists_mem_and_sub_one_mem :
    IsCoprime I J ↔ ∃ x ∈ I, x - 1 ∈ J := by
  rw [isCoprime_iff_exists]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, ?_⟩,
    fun ⟨x, hx, hx1⟩ ↦ ⟨x, hx, 1 - x, ?_, add_sub_cancel x 1⟩⟩
  · rw [← hab, sub_add_cancel_left]
    exact neg_mem hb
  · rw [← neg_sub]
    exact neg_mem hx1

open Pointwise in
/-- **The set is a coset of `I * J`.**  The elements of `I` congruent to `1` modulo `J` are a
translate of `I * J` by any one of them. -/
theorem setOf_mem_and_sub_one_mem_eq_vadd_mul {ξ : R} (hξI : ξ ∈ I) (hξJ : ξ - 1 ∈ J) :
    {x : R | x ∈ I ∧ x - 1 ∈ J} = ξ +ᵥ ((I * J : Ideal R) : Set R) := by
  -- the `Ideal R` ascription keeps `*` the ideal product: `open Pointwise` also gives `Set R` one
  rw [mul_eq_inf_of_isCoprime (isCoprime_iff_exists_mem_and_sub_one_mem.mpr ⟨ξ, hξI, hξJ⟩),
    setOf_mem_and_sub_one_mem_eq_vadd_inf hξI hξJ]

variable (I) in
/-- A section of reduction modulo `J` with values in `I` identifies `I` with the disjoint union
of translates of `I * J`. The pair `(x, b)` maps to the chosen representative of `x` plus `b`. -/
def quotientProdMulEquivOfSection (r : R ⧸ J → I)
    (hr : ∀ x, Ideal.Quotient.mk J (r x) = x) : (R ⧸ J) × (I * J : Ideal R) ≃ I := by
  have hcop : IsCoprime I J := isCoprime_iff_exists_mem_and_sub_one_mem.mpr
    ⟨r 1, (r 1).property, (Ideal.Quotient.mk_eq_one_iff_sub_mem (r 1 : R)).mp (hr 1)⟩
  exact
    { toFun := fun (x, b) ↦ ⟨r x + b, I.add_mem (r x).property (Ideal.mul_le_left b.property)⟩
      invFun := fun a ↦ (Ideal.Quotient.mk J a, ⟨a - r (Ideal.Quotient.mk J a), by
        rw [Ideal.mul_eq_inf_of_isCoprime hcop]
        exact ⟨I.sub_mem a.property (r _).property,
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hr _).symm⟩⟩)
      left_inv := fun (x, b) ↦ by
        have hb : Ideal.Quotient.mk J b = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right b.property)
        have hx : Ideal.Quotient.mk J ((r x : R) + b) = x := by rw [map_add, hr, hb, add_zero]
        have hsub : (r x : R) + b - r (Ideal.Quotient.mk J ((r x : R) + b)) = b := by
          rw [hx, add_sub_cancel_left]
        exact Prod.ext hx (Subtype.ext hsub)
      right_inv := fun a ↦ Subtype.ext (add_sub_cancel _ _) }

/-- The equivalence sends a residue class and an element of the product ideal to their translate. -/
@[simp]
theorem coe_quotientProdMulEquivOfSection_apply (r : R ⧸ J → I)
    (hr : ∀ x, Ideal.Quotient.mk J (r x) = x) (x : R ⧸ J) (b : (I * J : Ideal R)) :
    (I.quotientProdMulEquivOfSection r hr (x, b) : R) = (r x : R) + b :=
  (rfl)

/-- Reducing the translated element modulo `J` recovers its residue coordinate. -/
@[simp↓]
theorem mk_quotientProdMulEquivOfSection_apply (r : R ⧸ J → I)
    (hr : ∀ x, Ideal.Quotient.mk J (r x) = x) (x : R ⧸ J) (b : (I * J : Ideal R)) :
    Ideal.Quotient.mk J (I.quotientProdMulEquivOfSection r hr (x, b) : R) = x :=
  congrArg Prod.fst ((I.quotientProdMulEquivOfSection r hr).symm_apply_apply (x, b))

/-- The inverse takes the residue class of the given element of `I`. -/
@[simp]
theorem quotientProdMulEquivOfSection_symm_apply_fst (r : R ⧸ J → I)
    (hr : ∀ x, Ideal.Quotient.mk J (r x) = x) (a : I) :
    ((I.quotientProdMulEquivOfSection r hr).symm a).1 = Ideal.Quotient.mk J a :=
  (rfl)

/-- The second coordinate of the inverse subtracts the chosen residue representative. -/
@[simp]
theorem coe_quotientProdMulEquivOfSection_symm_apply_snd (r : R ⧸ J → I)
    (hr : ∀ x, Ideal.Quotient.mk J (r x) = x) (a : I) :
    (((I.quotientProdMulEquivOfSection r hr).symm a).2 : R) =
      (a : R) - r (Ideal.Quotient.mk J a) :=
  (rfl)

end CommRing

end Ideal
