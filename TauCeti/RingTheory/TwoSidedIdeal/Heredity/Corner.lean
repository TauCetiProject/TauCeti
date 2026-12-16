/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
public import TauCeti.RingTheory.Morita.Corner.Multiplication.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Semisimple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Morita.Corner.Multiplication.Opposite
import TauCeti.RingTheory.TwoSidedIdeal.Idempotent

/-!
# The multiplication criterion for heredity ideals

Let `e` be an idempotent of a ring `A` with semisimple radical quotient. The ideal `AeA`
is left heredity precisely when `eAe` is semisimple and multiplication
`Ae ⊗[eAe] eA → AeA` is bijective. Both conditions are invariant under passage to the
opposite ring. For the criterion at a fixed idempotent it suffices that the image of `e`
generate a semisimple left ideal in the radical quotient.

When the radical quotient is semisimple, every idempotent ideal satisfying the radical
condition has an idempotent generator. Thus `TwoSidedIdeal.isLeftHeredity_op_iff` applies
to an arbitrary two-sided ideal. In particular the result holds for semiprimary rings.

## References

* V. Dlab and C. M. Ringel, [A construction for quasi-hereditary algebras](
  https://www.numdam.org/item/CM_1989__70_2_155_0.pdf), p. 167, Lemmas 1 and 2.
* N. Gao, S. Koenig and C. Psaroudakis, [Recollements of abelian categories and ideals in
  heredity chains](https://arxiv.org/abs/1804.08848), Remark 2.2.
-/

public section

open MulOpposite
open scoped Pointwise

variable {A : Type*} [Ring A]

namespace IsIdempotentElem

variable {e : A} (he : IsIdempotentElem e)

/-- Suppose the image of `e` in the radical quotient generates a semisimple left ideal.
Then `AeA` is left heredity precisely when `eAe` is semisimple and multiplication is bijective. -/
theorem isLeftHeredity_span_iff
    [IsSemisimpleModule (A ⧸ Ring.jacobson A)
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson A) e} : Ideal (A ⧸ Ring.jacobson A))] :
    (TwoSidedIdeal.span {e}).IsLeftHeredity ↔
      IsSemisimpleRing he.Corner ∧ Function.Bijective he.idealMul := by
  constructor
  · intro h
    have := h.projective
    exact ⟨he.isSemisimpleRing_corner_iff.mpr h.radical, he.idealMul_injective,
      he.idealMul_surjective⟩
  · rintro ⟨h, hmul⟩
    have := Module.projective_of_isSemisimpleRing he.Corner ↥(e • (⊤ : Submodule ℤ A))
    exact ⟨he.asIdeal_span_mul_self, he.projective_iff_bijective_idealMul.mpr hmul,
      he.isSemisimpleRing_corner_iff.mp h⟩

end IsIdempotentElem

namespace TwoSidedIdeal

variable [IsSemisimpleRing (A ⧸ Ring.jacobson A)] (J : TwoSidedIdeal A)

/-- Idempotent description of the left heredity ideals over a ring with semisimple
radical quotient. -/
theorem isLeftHeredity_iff_exists_isIdempotentElem :
    J.IsLeftHeredity ↔ ∃ (e : A) (he : IsIdempotentElem e), span {e} = J ∧
      IsSemisimpleRing he.Corner ∧ Function.Bijective he.idealMul := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ :=
      J.exists_isIdempotentElem_span_eq_of_mul_eq_bot (Ring.jacobson A) h.idempotent h.radical
    exact ⟨e, he, rfl, he.isLeftHeredity_span_iff.mp h⟩
  · rintro ⟨e, he, rfl, h⟩
    exact he.isLeftHeredity_span_iff.mpr h

/-- Left and right heredity agree when the radical quotient is semisimple. -/
@[simp]
theorem isLeftHeredity_op_iff : J.op.IsLeftHeredity ↔ J.IsLeftHeredity := by
  have := (TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff A).mpr inferInstance
  suffices H : ∀ (e : A) (_ : IsIdempotentElem e), (span {e}).op.IsLeftHeredity ↔
      (span {e}).IsLeftHeredity by
    constructor
    · intro h
      obtain ⟨x, hx, hJ⟩ :=
        J.op.exists_isIdempotentElem_span_eq_of_mul_eq_bot (Ring.jacobson Aᵐᵒᵖ)
          h.idempotent h.radical
      have he : IsIdempotentElem (MulOpposite.unop x) := congrArg MulOpposite.unop hx.eq
      have hEq : span {MulOpposite.unop x} = J := by
        simpa [unop_span] using congrArg TwoSidedIdeal.unop hJ
      rw [← hEq] at h ⊢
      exact (H _ he).mp h
    · intro h
      obtain ⟨e, he, rfl⟩ :=
        J.exists_isIdempotentElem_span_eq_of_mul_eq_bot (Ring.jacobson A) h.idempotent h.radical
      exact (H e he).mpr h
  intro e he
  have hop : IsIdempotentElem (MulOpposite.op e) := congrArg MulOpposite.op he.eq
  have hJ : (TwoSidedIdeal.span {e}).op = TwoSidedIdeal.span {MulOpposite.op e} :=
    TwoSidedIdeal.unop_injective (by simp [TwoSidedIdeal.unop_span])
  rw [hJ, hop.isLeftHeredity_span_iff, he.isLeftHeredity_span_iff,
    (he.cornerOpAlgEquiv ℤ hop).toRingEquiv.isSemisimpleRing_iff,
    isSemisimpleRing_mulOpposite_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨(he.injective_idealMul_op_iff hop).mp h.1, he.idealMul_surjective⟩,
      fun h ↦ ⟨(he.injective_idealMul_op_iff hop).mpr h.1, hop.idealMul_surjective⟩⟩

end TwoSidedIdeal
