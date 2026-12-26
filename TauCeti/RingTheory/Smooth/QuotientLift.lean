/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic

/-!
# Formal smoothness of a quotient in terms of maps that kill the ideal

Let `Z` be an ideal of an `R`-algebra `A`. The algebra maps out of `A ⧸ Z` are the algebra maps out
of `A` that are zero on `Z`. This file states the lifting property of a formally smooth quotient
`A ⧸ Z` for these maps. For the functor of points of a closed subscheme `V(Z)` of `Spec A`, it says
that the points of `V(Z)` lift along nilpotent ideals. For the converse, ideals of square zero are
enough.

## Main declarations

* `Algebra.FormallySmooth.exists_le_ker_comp_eq`: lifting for a formally smooth quotient.
* `Algebra.FormallySmooth.quotient_of_forall_exists_le_ker_comp_eq`: the quotient is formally smooth
  if these maps lift.
-/

public section

namespace Algebra.FormallySmooth

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] {Z : Ideal A}

/-- If `A ⧸ Z` is formally smooth, then an algebra map `A → B ⧸ I` that is zero on `Z` lifts to an
algebra map `A → B` that is zero on `Z`, for each nilpotent ideal `I`. -/
theorem exists_le_ker_comp_eq [Algebra.FormallySmooth R (A ⧸ Z)] {B : Type w} [CommRing B]
    [Algebra R B] {I : Ideal B} (hI : IsNilpotent I) (f : A →ₐ[R] B ⧸ I)
    (hf : Z ≤ RingHom.ker (f : A →+* B ⧸ I)) :
    ∃ g : A →ₐ[R] B, Z ≤ RingHom.ker (g : A →+* B) ∧ (Ideal.Quotient.mkₐ R I).comp g = f := by
  have hf' : ∀ a ∈ Z, f a = 0 := fun a ha ↦ RingHom.mem_ker.mp (hf ha)
  obtain ⟨g, hg⟩ := exists_lift (R := R) I hI (Ideal.Quotient.liftₐ Z f hf')
  refine ⟨g.comp (Ideal.Quotient.mkₐ R Z), fun a ha ↦ ?_, ?_⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · rw [← AlgHom.comp_assoc, hg]
    exact Ideal.Quotient.liftₐ_comp Z f hf'

/-- If the algebra maps `A → B ⧸ I` that are zero on `Z` lift to algebra maps `A → B` that are zero
on `Z`, for all ideals `I` of square zero, then `A ⧸ Z` is formally smooth. -/
theorem quotient_of_forall_exists_le_ker_comp_eq
    (H : ∀ ⦃B : Type max u v⦄ [CommRing B] [Algebra R B] (I : Ideal B) (_ : I ^ 2 = ⊥)
      (f : A →ₐ[R] B ⧸ I), Z ≤ RingHom.ker (f : A →+* B ⧸ I) →
        ∃ g : A →ₐ[R] B, Z ≤ RingHom.ker (g : A →+* B) ∧ (Ideal.Quotient.mkₐ R I).comp g = f) :
    Algebra.FormallySmooth R (A ⧸ Z) := by
  refine .of_comp_surjective fun B _ _ I hI q ↦ ?_
  obtain ⟨g, hg, hgq⟩ := H I hI (q.comp (Ideal.Quotient.mkₐ R Z)) fun a ha ↦ by
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have hg' : ∀ a ∈ Z, g a = 0 := fun a ha ↦ RingHom.mem_ker.mp (hg ha)
  refine ⟨Ideal.Quotient.liftₐ Z g hg', Ideal.Quotient.algHom_ext _ ?_⟩
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, hgq]

end Algebra.FormallySmooth
