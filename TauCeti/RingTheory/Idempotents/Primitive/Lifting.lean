/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Lifting.Jacobson

/-!
# Primitive idempotents under reduction

If idempotents lift and the kernel lies in the Jacobson radical, reduction
preserves and reflects primitivity. To test a summand of the image of `e`,
lift it orthogonally to `1 - e`. This applies in particular to reduction
modulo the radical of a semiperfect ring.
-/

public section

namespace TauCeti

/-- An idempotent is primitive exactly when its image is primitive, provided
idempotents lift and the kernel lies in the Jacobson radical. -/
theorem isPrimitiveIdempotent_map_iff_of_ker_le_jacobson_of_surjOn
    {A B : Type*} [Ring A] [Ring B] {f : A →+* B}
    (hJ : RingHom.ker f ≤ Ring.jacobson A)
    (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e})
    {e : A} (he : IsIdempotentElem e) :
    IsPrimitiveIdempotent (f e) ↔ IsPrimitiveIdempotent e := by
  have hzero (x : A) (hx : IsIdempotentElem x) (h : f x = 0) : x = 0 :=
    hx.eq_zero_of_mem_jacobson (hJ (RingHom.mem_ker.mpr h))
  refine ⟨IsPrimitiveIdempotent.of_map_of_forall f he hzero, fun hp ↦
    isPrimitiveIdempotent_of_eq_zero_or_eq (he.map f) (mt (hzero e he) hp.ne_zero) ?_⟩
  intro a ha hea hae
  obtain ⟨b, hb, rfl, hbe, heb⟩ :=
    exists_isIdempotentElem_mul_eq_zero_of_ker_le_jacobson_of_surjOn hJ hf ha he.one_sub
      (by simp [mul_sub, hae]) (by simp [sub_mul, hea])
  rw [sub_mul, one_mul, sub_eq_zero] at heb
  rw [mul_sub, mul_one, sub_eq_zero] at hbe
  rcases hp.eq_zero_or_eq hb heb.symm hbe.symm with rfl | rfl <;> simp

end TauCeti
