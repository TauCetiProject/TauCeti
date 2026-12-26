/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finiteness over the image of an algebra homomorphism

Passing to the image replaces a finite algebra map by a finite inclusion. In particular
one can take a quotient of the target and work over the resulting image of the source.
-/

public section

/-- An algebra homomorphism is finite exactly when its target is a finite module over
the range, with the usual subalgebra action. -/
theorem AlgHom.finite_iff_finite_range {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    f.Finite ↔ Module.Finite f.range B := by
  have he : f.range.val.Finite ↔ Module.Finite f.range B :=
    RingHom.finite_algebraMap
  rw [← he]
  constructor
  · intro h
    apply AlgHom.Finite.of_comp_finite (f := f.rangeRestrict)
    rwa [AlgHom.val_comp_rangeRestrict]
  · intro h
    simpa only [AlgHom.val_comp_rangeRestrict] using
      h.comp (AlgHom.Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective)

/-- If `f : A →ₐ[R] B` is finite, then `B ⧸ K` is a finite module over the image of `A`
in `B ⧸ K`. -/
theorem AlgHom.Finite.finite_quotient_range {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {f : A →ₐ[R] B} (hf : f.Finite) (K : Ideal B) :
    Module.Finite ((Ideal.Quotient.mkₐ R K).comp f).range (B ⧸ K) := by
  rw [← AlgHom.finite_iff_finite_range]
  exact (AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective R K)).comp hf
