/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Cech.Descent
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Cech.Pushout
import TauCeti.RingTheory.Prismatic.Flat.Bounded

/-!
# Gluing sections that match on all common bounded prisms

Let `f i : (A, I) → (S i, J i)` be a finite jointly faithfully flat family of maps of prisms with
bounded source and orientable members. Sections `b i : S i` that agree after restriction to every
bounded prism under both `S i` and `S j`, for all `i` and `j`, come from a unique section over `A`.
This is the sheaf condition for the structure sheaf of the site of bounded prisms, stated without
completed tensor products. The same holds for the Hodge–Tate structure sheaf, with values `S i/J i`.

The members are orientable so that the completed overlaps are bounded prisms
(`TauCeti.Prism.Hom.exists_bounded_pushout`), on which matching can be tested. The descent results
in `TauCeti.RingTheory.Prismatic.Cech.Descent`, with matching on the overlaps, do not need this.

## Main results

* `TauCeti.Prism.Hom.JointlyFaithfullyFlat.existsUnique_of_compatible`: gluing in `A`.
* `TauCeti.Prism.Hom.JointlyFaithfullyFlat.existsUnique_quotient_of_compatible`: gluing in `A/I`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12.
-/

public section

universe u

namespace TauCeti.Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}
  {ι : Type*} [Finite ι] {S : ι → Type u} [∀ i, CommRing (S i)]
  [∀ i, DeltaRing p (S i)] {U : ∀ i, Prism p (S i)} {f : ∀ i, Hom P (U i)}

/-- **Gluing of sections.** For a finite jointly faithfully flat family with bounded source and
orientable members, sections that agree on every bounded prism under two members come from a unique
section over the source. The arrows of the site are opposite to the displayed maps of prisms. -/
theorem JointlyFaithfullyFlat.existsUnique_of_compatible (hf : JointlyFaithfullyFlat f)
    (hP : P.IsBounded) (ho : ∀ i, (U i).IsOrientable) (b : ∀ i, S i)
    (h : ∀ i j, ∀ {D : Type u} [CommRing D] [DeltaRing p D] {V : Prism p D}, V.IsBounded →
      ∀ (l : Hom (U i) V) (r : Hom (U j) V), l.comp (f i) = r.comp (f j) → l (b i) = r (b j)) :
    ∃! a : A, ∀ i, f i a = b i := by
  refine (hf.cech_eq_iff hP b).mp fun i j ↦ ?_
  obtain ⟨_, V, l, r, hb, _, _, hl, hr, he, -⟩ :=
    (f i).exists_bounded_pushout.{u,u,u} (f j) ((hf.isFlat i).isBounded hP)
      (ho i) (hf.isFlat j)
  have hh := h i j hb l r he
  simpa only [← coe_toRingHom, hl, hr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hh

/-- **Gluing of Hodge–Tate sections.** The analogue of
`TauCeti.Prism.Hom.JointlyFaithfullyFlat.existsUnique_of_compatible` for the quotients by the ideals
of the prisms. -/
theorem JointlyFaithfullyFlat.existsUnique_quotient_of_compatible (hf : JointlyFaithfullyFlat f)
    (hP : P.IsBounded) (ho : ∀ i, (U i).IsOrientable) (b : ∀ i, S i ⧸ (U i).ideal)
    (h : ∀ i j, ∀ {D : Type u} [CommRing D] [DeltaRing p D] {V : Prism p D}, V.IsBounded →
      ∀ (l : Hom (U i) V) (r : Hom (U j) V), l.comp (f i) = r.comp (f j) →
        l.reductionMap (b i) = r.reductionMap (b j)) :
    ∃! a : A ⧸ P.ideal, ∀ i, (f i).reductionMap a = b i := by
  refine (hf.cech_quotient_eq_iff hP b).mp fun i j ↦ ?_
  obtain ⟨_, V, l, r, hb, _, hI, hl, hr, he, -⟩ :=
    (f i).exists_bounded_pushout.{u,u,u} (f j) ((hf.isFlat i).isBounded hP)
      (ho i) (hf.isFlat j)
  have hh := h i j hb l r he
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (b i)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b j)
  rw [← hx, ← hy] at hh ⊢
  rw [reductionMap_mk, reductionMap_mk, Ideal.Quotient.eq, ← coe_toRingHom, ← coe_toRingHom,
    hl, hr, hI] at hh
  rw [quotientTo_mk, quotientTo_mk, Ideal.Quotient.eq]
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hh

end TauCeti.Prism.Hom
