/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Cech
public import TauCeti.RingTheory.Prismatic.Flat
import TauCeti.RingTheory.Prismatic.Bounded
import TauCeti.RingTheory.Prismatic.Flat.Bounded
import TauCeti.RingTheory.Flat.CompletelyFlat.Pi
import TauCeti.RingTheory.Flat.CompletelyFlat.Quotient

/-!
# Degree-zero Čech descent on bounded prisms

For a bounded prism `(A, I)`, the two structure rings are `A` and `A/I`. On the overlap
of two maps to `B` and `C` the matching equations are taken in the `(p,I)`-adic
completion of `B ⊗[A] C` and its quotient by the extension of `I`, respectively.

For a finite cover, complete faithful flatness of the product gives faithful flatness
modulo every power and after further reduction modulo `I`. Each member is flat, hence
bounded. This gives completeness for both rings. The equivalences below express the
equalizer condition, including uniqueness, for families and for a single cover.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Corollary 3.12.
-/

public section

open Algebra.TensorProduct
open scoped TensorProduct

universe u

namespace TauCeti.Prism

open DerivedDeRham

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]
  {P : Prism p A} {Q : Prism p B}

/-- On `A/I` the ideal of definition acts through `(p)`. -/
theorem IsBounded.isAdicComplete_quotient (hP : P.IsBounded) :
    IsAdicComplete P.idealOfDefinition (A ⧸ P.ideal) := by
  have h := hP.isAdicComplete_quotient_ideal_pow 1
  rw [pow_one] at h
  rw [← IsAdicComplete.map_algebraMap_iff (S := A ⧸ P.ideal)] at h ⊢
  rw [idealOfDefinition, Ideal.map_sup, Ideal.Quotient.algebraMap_eq,
    Ideal.map_quotient_self, sup_bot_eq]
  exact h

namespace Hom

private theorem isAdicComplete_of_bounded (f : Hom P Q) (hQ : Q.IsBounded) :
    letI := f.toRingHom.toAlgebra
    IsAdicComplete P.idealOfDefinition B := by
  let := f.toRingHom.toAlgebra
  rw [← IsAdicComplete.map_algebraMap_iff (S := B), idealOfDefinition, Ideal.map_sup,
    Ideal.map_span_natCast, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  exact hQ.isAdicComplete

private theorem isAdicComplete_quotient_of_bounded (f : Hom P Q) (hQ : Q.IsBounded) :
    letI := f.toRingHom.toAlgebra
    IsAdicComplete P.idealOfDefinition (B ⧸ P.ideal.map (algebraMap A B)) := by
  let := f.toRingHom.toAlgebra
  rw [← IsAdicComplete.map_algebraMap_iff (S := B), idealOfDefinition, Ideal.map_sup,
    Ideal.map_span_natCast, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  exact hQ.isAdicComplete_quotient

private theorem quotientMap_eq_iff (f : Hom P Q) (a : A ⧸ P.ideal) (b : B) :
    letI := f.toRingHom.toAlgebra
    f.quotientMap a = Ideal.Quotient.mk Q.ideal b ↔
      algebraMap (A ⧸ P.ideal) (B ⧸ P.ideal.map (algebraMap A B)) a = Ideal.Quotient.mk _ b := by
  let := f.toRingHom.toAlgebra
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientMap_mk, Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq,
    Ideal.Quotient.eq, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  rfl

section Family

variable {ι : Type u} {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, DeltaRing p (S i)]
  {U : ∀ i, Prism p (S i)} {f : ∀ i, Hom P (U i)}

/-- A finite family covers when the product is completely faithfully flat over the
source. No individual member is required to be faithful. -/
def IsCover (f : ∀ i, Hom P (U i)) : Prop :=
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  Finite ι ∧ IsCompletelyFaithfullyFlatModule A P.idealOfDefinition (ModuleCat.of A (∀ i, S i))

/-- Every member of a cover is flat. -/
theorem IsCover.isFlat (hf : IsCover f) (i : ι) : (f i).IsFlat := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  exact ((f i).isFlat_iff).2 (hf.2.isCompletelyFlatModule.of_pi i)

/-- Pairwise matching sections of the structure ring descend uniquely. -/
theorem IsCover.cech_eq_iff (hf : IsCover f) (hP : P.IsBounded)
    (b : ∀ i, S i) :
    (∀ i j, (f i).cechLeft (f j) (b i) = (f i).cechRight (f j) (b j)) ↔
      ∃! a : A, ∀ i, f i a = b i := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  have : Finite ι := hf.1
  have : IsAdicComplete P.idealOfDefinition A := hP.isAdicComplete
  have : ∀ i, IsAdicComplete P.idealOfDefinition (S i) :=
    fun i ↦ (f i).isAdicComplete_of_bounded ((hf.isFlat i).isBounded hP)
  refine ⟨fun h ↦ existsUnique_of_adicCompletion_eq_pi P.idealOfDefinition ?_ b h, ?_⟩
  · exact fun n ↦ (isCompletelyFaithfullyFlatModule_iff.1
      (hf.2.of_pow_le (le_refl (P.idealOfDefinition ^ n)))).2
  · rintro ⟨a, ha, -⟩ i j
    rw [← ha, ← ha]
    exact (((f i).cechLeft (f j)).commutes a).trans (((f i).cechRight (f j)).commutes a).symm

/-- Pairwise matching sections of the quotient structure ring descend uniquely. -/
theorem IsCover.cech_quotient_eq_iff (hf : IsCover f) (hP : P.IsBounded)
    (b : ∀ i, S i ⧸ (U i).ideal) :
    (∀ i j, (f i).quotientTo ((f i).cechLeft (f j)) (b i) =
      (f j).quotientTo ((f i).cechRight (f j)) (b j)) ↔
      ∃! a : A ⧸ P.ideal, ∀ i, (f i).quotientMap a = b i := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  have : Finite ι := hf.1
  have := hP.isAdicComplete_quotient
  have : ∀ i, IsAdicComplete P.idealOfDefinition (S i ⧸ P.ideal.map (algebraMap A (S i))) :=
    fun i ↦ (f i).isAdicComplete_quotient_of_bounded ((hf.isFlat i).isBounded hP)
  constructor
  · choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (b i)
    intro h
    simp only [← hx, quotientMap_eq_iff] at h ⊢
    refine existsUnique_quotient_of_adicCompletion_eq_pi P.idealOfDefinition P.ideal ?_ x ?_
    · exact fun n ↦ (isCompletelyFaithfullyFlatModule_iff.1
        (hf.2.of_pow_le (le_sup_left : P.idealOfDefinition ^ n ≤ _ ⊔ P.ideal))).2
    · exact fun i j ↦ Ideal.Quotient.eq.mp (h i j)
  · rintro ⟨a, ha, -⟩ i j
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← ha, ← ha, quotientMap_mk, quotientMap_mk]
    exact congrArg (Ideal.Quotient.mk _)
      ((((f i).cechLeft (f j)).commutes a).trans (((f i).cechRight (f j)).commutes a).symm)

/-- The empty family covers precisely over the zero prism. -/
theorem isCover_iff_of_isEmpty [IsEmpty ι] (f : ∀ i, Hom P (U i)) :
    IsCover f ↔ Subsingleton A := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  constructor
  · intro hf
    have h : Module.FaithfullyFlat (A ⧸ P.idealOfDefinition)
        ((A ⧸ P.idealOfDefinition) ⊗[A] (∀ i, S i)) :=
      (isCompletelyFaithfullyFlatModule_iff.1 hf.2).2
    have hs : Subsingleton (A ⧸ P.idealOfDefinition) :=
      (FaithfulSMul.algebraMap_injective (A ⧸ P.idealOfDefinition)
        ((A ⧸ P.idealOfDefinition) ⊗[A] (∀ i, S i))).subsingleton
    have ht : P.idealOfDefinition ≤ Ring.jacobson A :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 P.natCast_mem_jacobson) P.ideal_le_jacobson
    rw [Ideal.Quotient.subsingleton_iff.mp hs, top_le_iff, ← Ideal.jacobson_bot,
      Ideal.jacobson_eq_top_iff] at ht
    exact subsingleton_of_zero_eq_one ((Ideal.mem_bot.mp ((Ideal.eq_top_iff_one _).mp ht)).symm)
  · intro h
    have : Module.FaithfullyFlat A (∀ i, S i) :=
      ⟨fun m hm ↦ (hm.ne_top (Subsingleton.elim _ _)).elim⟩
    exact ⟨inferInstance, isCompletelyFaithfullyFlatModule_of_faithfullyFlat
      (ModuleCat.of A (∀ i, S i))⟩

end Family

/-- The one-member covers are exactly the faithfully flat maps of prisms. -/
theorem isCover_singleton_iff (f : Hom P Q) :
    IsCover (fun _ : PUnit.{u+1} ↦ f) ↔ f.IsFaithfullyFlat := by
  let := f.toRingHom.toAlgebra
  let e := (LinearEquiv.funUnique PUnit.{u+1} A B).toModuleIso
  rw [f.isFaithfullyFlat_iff]
  exact ⟨fun h ↦ h.2.of_iso e, fun h ↦ ⟨inferInstance, h.of_iso e.symm⟩⟩

/-- The structure ring is the equalizer for a single faithfully flat cover. -/
theorem IsFaithfullyFlat.cech_eq_iff {f : Hom P Q} (hf : f.IsFaithfullyFlat)
    (hP : P.IsBounded) (b : B) :
    f.cechLeft f b = f.cechRight f b ↔ ∃! a : A, f a = b := by
  simpa only [forall_const] using
    ((isCover_singleton_iff f).mpr hf).cech_eq_iff hP (fun _ ↦ b)

/-- The quotient by the prism ideal is the equalizer for a single faithfully flat cover. -/
theorem IsFaithfullyFlat.cech_quotient_eq_iff {f : Hom P Q} (hf : f.IsFaithfullyFlat)
    (hP : P.IsBounded) (b : B ⧸ Q.ideal) :
    f.quotientTo (f.cechLeft f) b = f.quotientTo (f.cechRight f) b ↔
      ∃! a : A ⧸ P.ideal, f.quotientMap a = b := by
  simpa only [forall_const] using
    ((isCover_singleton_iff f).mpr hf).cech_quotient_eq_iff hP (fun _ ↦ b)

end Hom

end TauCeti.Prism
