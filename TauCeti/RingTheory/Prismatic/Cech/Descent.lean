/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Cech.Basic
public import TauCeti.RingTheory.Prismatic.Flat.Family
public import TauCeti.RingTheory.Prismatic.Reduction
import TauCeti.RingTheory.Flat.Amitsur.Completion
import TauCeti.RingTheory.Prismatic.Bounded.Hom
import TauCeti.RingTheory.Prismatic.Flat.Bounded

/-!
# Degree-zero Čech descent on bounded prisms

Let `(A, I)` be a bounded prism and `f i : (A, I) → (S i, J i)` a finite jointly faithfully flat
family of maps of prisms. A family of sections `b i : S i` comes from a section over `A` exactly
when `b i` and `b j` have the same image in the completed overlap of `f i` and `f j` for all `i` and
`j`, and that section is then unique. The same holds for the Hodge–Tate structure rings `A/I` and
`S i/J i`, with the quotients of the completed overlaps by the extension of `I`.

These are the equalizer statements in degree zero for the structure sheaves of the site of bounded
prisms. Every `S i` is bounded, hence complete, and the product of the `S i` is faithfully flat
modulo every power of `(p, I)`, so the descent of `TauCeti.RingTheory.Flat.Amitsur.Completion`
applies. No prism of the family has to be orientable.

## Main results

* `TauCeti.Prism.Hom.JointlyFaithfullyFlat.cech_eq_iff`,
  `TauCeti.Prism.Hom.JointlyFaithfullyFlat.cech_quotient_eq_iff`: descent for a finite family.
* `TauCeti.Prism.Hom.IsFaithfullyFlat.cech_eq_iff`,
  `TauCeti.Prism.Hom.IsFaithfullyFlat.cech_quotient_eq_iff`: descent for a single map.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12.
-/

public section

universe u

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}

section Family

variable {ι : Type*} [Finite ι] {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, DeltaRing p (S i)]
  {U : ∀ i, Prism p (S i)} {f : ∀ i, Hom P (U i)}

/-- **Descent of sections along a finite family.** For a finite jointly faithfully flat family over
a bounded prism, sections over the members match on all pairwise completed overlaps exactly when
they come from a unique section over the base. -/
theorem JointlyFaithfullyFlat.cech_eq_iff (hf : JointlyFaithfullyFlat f) (hP : P.IsBounded)
    (b : ∀ i, S i) :
    (∀ i j, (f i).cechLeft (f j) (b i) = (f i).cechRight (f j) (b j)) ↔
      ∃! a : A, ∀ i, f i a = b i := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  have : IsAdicComplete P.idealOfDefinition A := hP.isAdicComplete
  have (i : ι) : IsAdicComplete P.idealOfDefinition (S i) :=
    (f i).isAdicComplete_of_isBounded ((hf.isFlat i).isBounded hP)
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, _⟩ i j ↦ ?_⟩
  · simpa only [RingHom.algebraMap_toAlgebra, coe_toRingHom] using
      Ideal.existsUnique_of_adicCompletion_eq_pi P.idealOfDefinition
        (fun n ↦ hf.faithfullyFlat_quotient_tensorProduct_pi
          (fun i ↦ (RingHom.algebraMap_toAlgebra (f i).toRingHom).symm) (le_refl (_ ^ n))) b
        (by simpa only [cechLeft_apply, cechRight_apply] using h)
  · rw [← ha i, ← ha j]
    exact (f i).cechLeft_map_eq_cechRight_map (f j) a

/-- **Descent of Hodge–Tate sections along a finite family.** For a finite jointly faithfully flat
family over a bounded prism `(A, I)`, sections of the quotients `S i/J i` match on all pairwise
completed overlaps modulo `I` exactly when they come from a unique element of `A/I`. -/
theorem JointlyFaithfullyFlat.cech_quotient_eq_iff (hf : JointlyFaithfullyFlat f)
    (hP : P.IsBounded) (b : ∀ i, S i ⧸ (U i).ideal) :
    (∀ i j, (f i).quotientMap ((f i).cechLeft (f j)) (b i) =
      (f j).quotientMap ((f i).cechRight (f j)) (b j)) ↔
      ∃! a : A ⧸ P.ideal, ∀ i, (f i).reductionMap a = b i := by
  let : ∀ i, Algebra A (S i) := fun i ↦ (f i).toRingHom.toAlgebra
  have := hP.isAdicComplete_quotient
  have (i : ι) : IsAdicComplete P.idealOfDefinition (S i ⧸ P.ideal.map (algebraMap A (S i))) :=
    (f i).isAdicComplete_quotient_of_isBounded ((hf.isFlat i).isBounded hP)
  refine ⟨?_, fun ⟨a, ha, _⟩ i j ↦ ?_⟩
  · choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (b i)
    intro h
    simp only [← hx, reductionMap_eq_iff, quotientMap_mk, cechLeft_apply, cechRight_apply] at h ⊢
    exact Ideal.existsUnique_quotient_of_adicCompletion_eq_pi P.idealOfDefinition P.ideal
      (fun n ↦ hf.faithfullyFlat_quotient_tensorProduct_pi
        (fun i ↦ (RingHom.algebraMap_toAlgebra (f i).toRingHom).symm)
        (le_sup_left : P.idealOfDefinition ^ n ≤ _ ⊔ P.ideal)) x
      fun i j ↦ Ideal.Quotient.eq.mp (h i j)
  · rw [← ha i, ← ha j, quotientMap_reductionMap, quotientMap_reductionMap]

end Family

variable {B : Type u} [CommRing B] [DeltaRing p B] {Q : Prism p B}

/-- **Descent of sections along a faithfully flat map** of prisms with bounded source: `b` has equal
images in the completed overlap of `f` with itself exactly when it comes from a unique section over
the source. -/
theorem IsFaithfullyFlat.cech_eq_iff {f : Hom P Q} (hf : f.IsFaithfullyFlat)
    (hP : P.IsBounded) (b : B) :
    f.cechLeft f b = f.cechRight f b ↔ ∃! a : A, f a = b := by
  simpa only [forall_const] using
    (jointlyFaithfullyFlat_iff_of_unique (f := fun _ : Unit ↦ f)).2 hf |>.cech_eq_iff hP fun _ ↦ b

/-- **Descent of Hodge–Tate sections along a faithfully flat map** of prisms with bounded source. -/
theorem IsFaithfullyFlat.cech_quotient_eq_iff {f : Hom P Q} (hf : f.IsFaithfullyFlat)
    (hP : P.IsBounded) (b : B ⧸ Q.ideal) :
    f.quotientMap (f.cechLeft f) b = f.quotientMap (f.cechRight f) b ↔
      ∃! a : A ⧸ P.ideal, f.reductionMap a = b := by
  simpa only [forall_const] using
    (jointlyFaithfullyFlat_iff_of_unique (f := fun _ : Unit ↦ f)).2 hf
      |>.cech_quotient_eq_iff hP fun _ ↦ b

end TauCeti.Prism.Hom
