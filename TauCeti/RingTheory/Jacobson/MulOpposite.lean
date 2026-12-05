/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.Jacobson.Semiperfect

/-!
# The Jacobson radical, and semiprimary and semiperfect rings, are left-right symmetric

`Ring.jacobson R` is the intersection of the maximal *left* ideals of `R`, so nothing about the
definition is symmetric in the two sides. Mathlib knows the resulting ideal is two-sided, but it
does not record the sharper statement that the *same* ideal is cut out by the maximal right
ideals, and consequently it leaves the transfer of `IsSemiprimaryRing` to the opposite ring as a
`proof_wanted` in `Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean`, annotated "Need
left-right symmetry of Jacobson radical".

This file supplies that symmetry and the transfer of semiprimarity it was wanted for. The route is
the elementwise description of the radical proved in `TauCeti/RingTheory/Jacobson/Basic.lean`: `x`
lies in `Ring.jacobson R` exactly when `1 + y * x` is a unit for every `y`, and hence, by
`TauCeti.isUnit_one_add_mul_comm`, exactly when `1 + x * y` is a unit for every `y`. The second
description is the first one read in `Rᵐᵒᵖ`, so the radical of the opposite ring is the opposite
of the radical.

## Main results

* `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`: `MulOpposite.op x` lies in `Ring.jacobson Rᵐᵒᵖ`
  exactly when `x` lies in `Ring.jacobson R` -- the left-right symmetry, in membership form.
* `TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv`: the resulting identification
  `Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ ≃+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ`, as an isomorphism of algebras
  `TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv`. The two residue rings have the same length
  (`TauCeti.Ring.length_quotient_jacobson_mulOpposite`) and the same dimension
  (`TauCeti.Ring.finrank_quotient_jacobson_mulOpposite`).
* `TauCeti.isSemiprimaryRing_mulOpposite_iff` and `TauCeti.IsSemiprimaryRing.mulOpposite`:
  semiprimarity passes to the opposite ring.
* `TauCeti.isSemiperfectRing_mulOpposite_iff` and `TauCeti.IsSemiperfectRing.mulOpposite`:
  so does semiperfectness, since idempotents of the two radical quotients correspond.

Hopkins-Levitzki, `IsSemiprimaryRing.isNoetherian_iff_isArtinian`, applies to `Rᵐᵒᵖ` through the
instance `TauCeti.IsSemiprimaryRing.mulOpposite`. For a semiprimary ring `R` (for instance a left
Artinian ring) this settles that `Rᵐᵒᵖ` is Noetherian exactly when it is Artinian, the statement
that `WedderburnArtin.lean` records as waiting on the same symmetry.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Chapter 8, introduction, p. 345,
  for the left-right symmetry of semiperfectness.
-/

public section

namespace TauCeti

open MulOpposite

variable (R : Type*) [Ring R]

namespace Ring

variable {R}

/-- **Left-right symmetry of the Jacobson radical**: the intersection of the maximal left ideals
of `Rᵐᵒᵖ` is the opposite of the intersection of the maximal left ideals of `R`, which is to say
that the Jacobson radical of `R` is also the intersection of its maximal right ideals. -/
theorem op_mem_jacobson_mulOpposite_iff {x : R} :
    op x ∈ Ring.jacobson Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  rw [mem_jacobson_iff_isUnit_one_add_mul_left, mem_jacobson_iff_isUnit_one_add_mul_right,
    op_surjective.forall]
  exact forall_congr' fun y => by rw [← op_one, ← op_mul, ← op_add, isUnit_op]

/-- `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` phrased for an element of `Rᵐᵒᵖ`. -/
@[simp]
theorem mem_jacobson_mulOpposite_iff {X : Rᵐᵒᵖ} :
    X ∈ Ring.jacobson Rᵐᵒᵖ ↔ X.unop ∈ Ring.jacobson R := by
  conv_lhs => rw [← op_unop X]
  exact op_mem_jacobson_mulOpposite_iff

/-- The Jacobson radical of `Rᵐᵒᵖ` is, as a set, the `op`-image of the Jacobson radical of `R`. -/
theorem coe_jacobson_mulOpposite (R : Type*) [Ring R] :
    (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) = unop ⁻¹' (Ring.jacobson R) :=
  Set.ext fun _ => mem_jacobson_mulOpposite_iff

/-- The symmetry passes to the powers of the radical: `op` reverses products, so a product of `n`
elements of `Ring.jacobson R` is the opposite of a product of `n` elements of
`Ring.jacobson Rᵐᵒᵖ`, taken in the other order.

This is the forward half of `TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff`, which is the form
to use. -/
private theorem op_mem_jacobson_pow (n : ℕ) (x : R) (hx : x ∈ Ring.jacobson R ^ n) :
    op x ∈ Ring.jacobson Rᵐᵒᵖ ^ n := by
  induction n generalizing x with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [op_mul, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (op_mem_jacobson_mulOpposite_iff.mpr hb) (ih a ha)
    · rw [op_add]
      exact Ideal.add_mem _ ha hb

/-- The reverse half of `TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff`, the same induction run
in the opposite ring. -/
private theorem unop_mem_jacobson_pow (n : ℕ) (X : Rᵐᵒᵖ) (hX : X ∈ Ring.jacobson Rᵐᵒᵖ ^ n) :
    X.unop ∈ Ring.jacobson R ^ n := by
  induction n generalizing X with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [Submodule.pow_succ] at hX
    refine Submodule.mul_induction_on hX (fun A hA B hB => ?_) (fun A B hA hB => ?_)
    · rw [unop_mul, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (mem_jacobson_mulOpposite_iff.mp hB) (ih A hA)
    · rw [unop_add]
      exact Ideal.add_mem _ hA hB

/-- The left-right symmetry of the Jacobson radical, at the level of powers: `op x` lies in the
`n`-th power of `Ring.jacobson Rᵐᵒᵖ` exactly when `x` lies in the `n`-th power of
`Ring.jacobson R`. -/
theorem op_mem_jacobson_mulOpposite_pow_iff {x : R} {n : ℕ} :
    op x ∈ Ring.jacobson Rᵐᵒᵖ ^ n ↔ x ∈ Ring.jacobson R ^ n := by
  refine ⟨fun h => ?_, op_mem_jacobson_pow n x⟩
  have h' := unop_mem_jacobson_pow n (op x) h
  rwa [unop_op] at h'

/-- `TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff` phrased for an element of `Rᵐᵒᵖ`. -/
@[simp]
theorem mem_jacobson_mulOpposite_pow_iff {X : Rᵐᵒᵖ} {n : ℕ} :
    X ∈ Ring.jacobson Rᵐᵒᵖ ^ n ↔ X.unop ∈ Ring.jacobson R ^ n := by
  conv_lhs => rw [← op_unop X]
  exact op_mem_jacobson_mulOpposite_pow_iff

variable (R)

/-- Nilpotence of the Jacobson radical is left-right symmetric: the two radicals have the same
vanishing powers. -/
theorem isNilpotent_jacobson_mulOpposite_iff :
    IsNilpotent (Ring.jacobson Rᵐᵒᵖ) ↔ IsNilpotent (Ring.jacobson R) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, eq_bot_iff.mpr fun x hx => ?_⟩
    have hx' := op_mem_jacobson_mulOpposite_pow_iff.mpr hx
    rw [hn] at hx'
    simpa [Ideal.mem_bot] using hx'
  · rintro ⟨n, hn⟩
    refine ⟨n, eq_bot_iff.mpr fun X hX => ?_⟩
    have hX' := mem_jacobson_mulOpposite_pow_iff.mp hX
    rw [hn] at hX'
    simpa [Ideal.mem_bot] using hX'

/-- Reduction modulo the Jacobson radical, read in the opposite ring: this sends `op x` to
`op (Ideal.Quotient.mk (Ring.jacobson R) x)`. -/
private def opQuotientMk : Rᵐᵒᵖ →+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
  RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))

/-- `TauCeti.Ring.opQuotientMk` on `op`-generators. This is how `RingHom.op` is defined, so the
computation is definitional; every later use of `TauCeti.Ring.opQuotientMk` goes through this
lemma rather than through the definition. -/
private theorem opQuotientMk_op (x : R) :
    opQuotientMk R (op x) = op (Ideal.Quotient.mk (Ring.jacobson R) x) := rfl

/-- `TauCeti.Ring.opQuotientMk` is surjective, since `Ideal.Quotient.mk` is. -/
private theorem opQuotientMk_surjective : Function.Surjective (opQuotientMk R) := fun Y => by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective Y.unop
  exact ⟨op x, by rw [opQuotientMk_op, hx, op_unop]⟩

/-- The kernel of `TauCeti.Ring.opQuotientMk` is the Jacobson radical of `Rᵐᵒᵖ`: this is the
left-right symmetry again. -/
private theorem ker_opQuotientMk : RingHom.ker (opQuotientMk R) = Ring.jacobson Rᵐᵒᵖ := by
  ext X
  induction X using MulOpposite.rec' with
  | _ x =>
    rw [RingHom.mem_ker, opQuotientMk_op, op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
      op_mem_jacobson_mulOpposite_iff]

/-- Reduction modulo the Jacobson radical commutes with passing to the opposite ring. -/
noncomputable def quotientJacobsonMulOppositeRingEquiv :
    Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ ≃+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
  (Ideal.quotEquivOfEq (ker_opQuotientMk R).symm).trans
    (RingHom.quotientKerEquivOfSurjective (opQuotientMk_surjective R))

/-- `TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv` is reduction modulo the radical read in
`Rᵐᵒᵖ`: it sends the class of `op x` to the opposite of the class of `x`. -/
@[simp]
theorem quotientJacobsonMulOppositeRingEquiv_mk (x : R) :
    quotientJacobsonMulOppositeRingEquiv R (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) (op x)) =
      op (Ideal.Quotient.mk (Ring.jacobson R) x) := by
  rw [quotientJacobsonMulOppositeRingEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, opQuotientMk_op]

/-- The inverse of `TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv`, on generators. -/
@[simp]
theorem quotientJacobsonMulOppositeRingEquiv_symm_op_mk (x : R) :
    (quotientJacobsonMulOppositeRingEquiv R).symm (op (Ideal.Quotient.mk (Ring.jacobson R) x)) =
      Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) (op x) :=
  (RingEquiv.symm_apply_eq _).mpr (quotientJacobsonMulOppositeRingEquiv_mk R x).symm

/-- `TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv` as an isomorphism of `k`-algebras, for an
algebra `R` over a commutative ring `k`. -/
noncomputable def quotientJacobsonMulOppositeAlgEquiv (k : Type*) [CommRing k] [Algebra k R] :
    (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) ≃ₐ[k] (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
  .ofCommutes (e := quotientJacobsonMulOppositeRingEquiv R) fun c ↦ by
    rw [← Ideal.Quotient.mk_algebraMap, MulOpposite.algebraMap_apply,
      quotientJacobsonMulOppositeRingEquiv_mk, Ideal.Quotient.mk_algebraMap,
      MulOpposite.algebraMap_apply]

/-- `TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv` is the ring isomorphism
`TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv`. -/
@[simp]
theorem quotientJacobsonMulOppositeAlgEquiv_apply (k : Type*) [CommRing k] [Algebra k R]
    (x : Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :
    quotientJacobsonMulOppositeAlgEquiv R k x = quotientJacobsonMulOppositeRingEquiv R x :=
  (rfl)

/-- The quotients of an algebra and its opposite by their Jacobson radicals have the same
length over the base ring. -/
theorem length_quotient_jacobson_mulOpposite (k : Type*) [CommRing k] [Algebra k R] :
    Module.length k (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) = Module.length k (R ⧸ Ring.jacobson R) :=
  ((quotientJacobsonMulOppositeAlgEquiv R k).toLinearEquiv.trans
    (MulOpposite.opLinearEquiv k).symm).length_eq

/-- **The residue ring modulo the Jacobson radical has the same dimension for the opposite
algebra**: over a commutative ring `k`, `Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ` and `R ⧸ Ring.jacobson R` have
the same `k`-dimension, through `TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv`. -/
theorem finrank_quotient_jacobson_mulOpposite (k : Type*) [CommRing k] [Algebra k R] :
    Module.finrank k (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) = Module.finrank k (R ⧸ Ring.jacobson R) :=
  (quotientJacobsonMulOppositeAlgEquiv R k).toLinearEquiv.finrank_eq.trans
    (MulOpposite.opLinearEquiv k).symm.finrank_eq

/-- Semisimplicity of the quotient by the Jacobson radical is left-right symmetric. -/
theorem isSemisimpleRing_quotient_jacobson_mulOpposite_iff :
    IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) ↔ IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  (quotientJacobsonMulOppositeRingEquiv R).isSemisimpleRing_iff.trans
    isSemisimpleRing_mulOpposite_iff

end Ring

/-- **Semiprimarity is left-right symmetric**, discharging Mathlib's `proof_wanted`
`isSemiprimaryRing_mulOpposite_iff`. -/
theorem isSemiprimaryRing_mulOpposite_iff : IsSemiprimaryRing Rᵐᵒᵖ ↔ IsSemiprimaryRing R := by
  rw [isSemiprimaryRing_iff, isSemiprimaryRing_iff,
    Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff,
    Ring.isNilpotent_jacobson_mulOpposite_iff]

/-- The opposite of a semiprimary ring is semiprimary, discharging Mathlib's `proof_wanted`
`IsSemiprimaryRing.mulOpposite`. -/
instance IsSemiprimaryRing.mulOpposite [IsSemiprimaryRing R] : IsSemiprimaryRing Rᵐᵒᵖ :=
  (isSemiprimaryRing_mulOpposite_iff R).mpr ‹_›

/-- **Semiperfectness is left-right symmetric** (Lam, Chapter 8, introduction, p. 345): the radical
quotients of `R` and `Rᵐᵒᵖ` are opposite rings, and an idempotent lifts in one exactly when its
opposite lifts in the other. -/
@[simp]
theorem isSemiperfectRing_mulOpposite_iff : IsSemiperfectRing Rᵐᵒᵖ ↔ IsSemiperfectRing R := by
  let e := Ring.quotientJacobsonMulOppositeRingEquiv R
  have hss := Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R
  refine ⟨fun h ↦ ⟨hss.mp h.isSemisimpleRing, fun x hx ↦ ?_⟩,
    fun h ↦ ⟨hss.mpr h.isSemisimpleRing, fun x hx ↦ ?_⟩⟩
  -- Multiplication in `Rᵐᵒᵖ` is defined through `op` and `unop`, so applying either to `x * x = x`
  -- transports idempotence.
  · have hx' : IsIdempotentElem (op x) := congrArg op hx
    obtain ⟨f, hf, hfx⟩ := h.exists_isIdempotentElem_eq (e.symm (op x)) (hx'.map e.symm)
    refine ⟨f.unop, congrArg unop hf, op_injective ?_⟩
    rw [← Ring.quotientJacobsonMulOppositeRingEquiv_mk, op_unop, hfx, RingEquiv.apply_symm_apply]
  · have hx' : IsIdempotentElem (e x).unop := congrArg unop (hx.map e)
    obtain ⟨f, hf, hfx⟩ := h.exists_isIdempotentElem_eq (e x).unop hx'
    refine ⟨op f, congrArg op hf, e.injective ?_⟩
    rw [Ring.quotientJacobsonMulOppositeRingEquiv_mk, hfx, op_unop]

/-- The opposite of a semiperfect ring is semiperfect. -/
instance IsSemiperfectRing.mulOpposite [IsSemiperfectRing R] : IsSemiperfectRing Rᵐᵒᵖ :=
  (isSemiperfectRing_mulOpposite_iff R).mpr ‹_›

end TauCeti
