/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Scalar action on the kernel of completion

For a regular action of `r` on `M`, multiplication by `r` is an
automorphism of the intersection of the submodules `rⁿ M`. No
separatedness hypothesis on `M` is needed.
-/

public section

open AdicCompletion Submodule
open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

theorem IsSMulRegular.bijective_smul_ker_adicCompletionOf (h : IsSMulRegular M r) :
    Function.Bijective fun a : LinearMap.ker (of (Ideal.span {r}) M) ↦ r • a := by
  refine ⟨fun a b hab ↦ Subtype.ext (h (congrArg Subtype.val hab)), fun a ↦ ?_⟩
  have ha : of (Ideal.span {r}) M a.val = 0 := a.property
  have hm := congrArg (eval (Ideal.span {r}) M 1) ha
  rw [eval_of, _root_.map_zero, mkQ_apply, Quotient.mk_eq_zero, pow_one,
    ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hm
  obtain ⟨b, -, hb⟩ := hm
  have he : of (Ideal.span {r}) M b = 0 := by
    apply h.adicCompletion
    change r • of (Ideal.span {r}) M b = r • (0 : AdicCompletion (Ideal.span {r}) M)
    rw [← map_smul, hb, ha, smul_zero]
  exact ⟨⟨b, he⟩, Subtype.ext hb⟩
