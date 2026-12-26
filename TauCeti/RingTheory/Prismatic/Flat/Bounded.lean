/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Flat
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Flat
import TauCeti.RingTheory.Flat.CompletelyFlat.Quotient

/-!
# Flat maps out of bounded prisms

Flatness modulo each power of the ideal of definition suffices for the target to
be bounded. This applies both to flat maps of prisms and to completed tensor products.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Lemma 3.7(2)–(3).
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime]

/-- A prism over a bounded prism `(A, I)` is bounded if it is flat modulo every
power of `(p, I)`. Only the underlying ring map and equality of the extended ideals
are needed. -/
theorem isBounded_of_flat_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
    (hp : P.IsBounded) (hI : P.ideal.map (algebraMap A B) = Q.ideal)
    (hflat : ∀ n : ℕ, Module.Flat (A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal) ^ n)
      ((A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal) ^ n) ⊗[A] B)) :
    Q.IsBounded := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp hp
  refine Q.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨k, ?_⟩
  have hc := Q.isDerivedComplete.quotient_of_fg Q.isDerivedComplete Q.fg_ideal
  have ht := Ideal.bounded_torsion_of_flat_quotient hk hflat (by
    rw [hI, map_natCast]
    exact hc.of_le le_sup_left)
  rw [hI, map_natCast] at ht
  exact ht

/-- The target of a flat map from a bounded prism is bounded (Bhatt–Scholze, Lemma 3.7). -/
theorem Hom.IsFlat.isBounded {A B : Type u} [CommRing A] [CommRing B] [DeltaRing p A]
    [DeltaRing p B] {P : Prism p A} {Q : Prism p B} {f : Hom P Q}
    (hf : f.IsFlat) (hp : P.IsBounded) : Q.IsBounded := by
  let := f.toRingHom.toAlgebra
  refine isBounded_of_flat_quotient hp f.map_ideal_eq fun n ↦ ?_
  exact (DerivedDeRham.isCompletelyFlatModule_iff.mp
    ((f.isFlat_iff.mp hf).of_pow_le (le_refl ((Ideal.span {(p : A)} ⊔ P.ideal) ^ n)))).2

end TauCeti.Prism
