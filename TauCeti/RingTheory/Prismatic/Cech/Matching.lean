/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Cech.Descent
public import TauCeti.RingTheory.Prismatic.Envelope.Basic
public import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Prismatic.Cech.Pushout
import TauCeti.RingTheory.Prismatic.Flat.Bounded

/-!
# Matching families of sections on bounded prisms

Over an orientable bounded prism, the completed tensor products in the Čech
equalizers are bounded pushouts. This identifies matching on those products with
matching after restriction to every common bounded prism. The prismatic envelope
of the ordinary tensor product also maps to the completed tensor product. We use
no boundedness assumption on the envelope.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Corollary 3.12.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u

namespace TauCeti.Prism.Hom

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- Orientability passes along a map of prisms. -/
theorem isOrientable (f : Hom P Q) (ho : P.IsOrientable) : Q.IsOrientable := by
  rw [Q.isOrientable_iff, ← f.map_ideal_eq]
  have := P.isOrientable_iff.mp ho
  infer_instance

section Family

variable {ι : Type u} {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, DeltaRing p (S i)]
  {U : ∀ i, Prism p (S i)} {f : ∀ i, Hom P (U i)}

/-- The sheaf condition for the structure ring on a finite cover with orientable
bounded base. The site arrows are opposite to the displayed maps of prisms. -/
theorem IsCover.existsUnique_of_compatible (hf : IsCover f) (hP : P.IsBounded)
    (ho : P.IsOrientable) (b : ∀ i, S i)
    (h : ∀ i j, ∀ {D : Type u} [CommRing D] [DeltaRing p D] {V : Prism p D}, V.IsBounded →
      ∀ (l : Hom (U i) V) (r : Hom (U j) V), l.comp (f i) = r.comp (f j) → l (b i) = r (b j)) :
    ∃! a : A, ∀ i, f i a = b i := by
  refine (hf.cech_eq_iff hP b).mp fun i j ↦ ?_
  obtain ⟨_, V, l, r, hb, _, _, hl, hr, he, -⟩ :=
    (f i).exists_bounded_pushout.{u,u} (f j) ((hf.isFlat i).isBounded hP)
      ((f i).isOrientable ho) (hf.isFlat j)
  have hh := h i j hb l r he
  rw [← coe_toRingHom, ← coe_toRingHom, hl, hr] at hh
  exact hh

/-- The sheaf condition for the quotient structure ring on the same covers. -/
theorem IsCover.existsUnique_quotient_of_compatible (hf : IsCover f) (hP : P.IsBounded)
    (ho : P.IsOrientable) (b : ∀ i, S i ⧸ (U i).ideal)
    (h : ∀ i j, ∀ {D : Type u} [CommRing D] [DeltaRing p D] {V : Prism p D}, V.IsBounded →
      ∀ (l : Hom (U i) V) (r : Hom (U j) V), l.comp (f i) = r.comp (f j) →
        l.quotientMap (b i) = r.quotientMap (b j)) :
    ∃! a : A ⧸ P.ideal, ∀ i, (f i).quotientMap a = b i := by
  refine (hf.cech_quotient_eq_iff hP b).mp fun i j ↦ ?_
  obtain ⟨_, V, l, r, hb, _, hI, hl, hr, he, -⟩ :=
    (f i).exists_bounded_pushout.{u,u} (f j) ((hf.isFlat i).isBounded hP)
      ((f i).isOrientable ho) (hf.isFlat j)
  have hh := h i j hb l r he
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (b i)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b j)
  rw [← hx, ← hy] at hh ⊢
  rw [quotientMap_mk, quotientMap_mk, Ideal.Quotient.eq, ← coe_toRingHom, ← coe_toRingHom,
    hl, hr, hI] at hh
  exact Ideal.Quotient.eq.mpr hh

end Family

/-- An envelope of the ordinary tensor product maps to the bounded Čech overlap.
The comparison is made under the tensor product and respects the prism ideals. -/
theorem exists_cech_envelope (f : Hom P Q) (g : Hom P R) (hb : Q.IsBounded)
    (ho : Q.IsOrientable) (hg : g.IsFlat) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := tensorProduct p (show IsDeltaMap p (algebraMap A B) from f.isDeltaMap)
      (show IsDeltaMap p (algebraMap A C) from g.isDeltaMap)
    let T := B ⊗[A] C
    let D := Algebra.TensorProduct.adicCompletion P.idealOfDefinition B C
    ∃ (E : Type u) (_ : CommRing E) (_ : DeltaRing p E) (_ : Algebra T E) (W : Prism p E),
      IsEnvelope.{u,u,u} (P.ideal.map (algebraMap A T)) W ∧ W.IsOrientable ∧
      ∃ (_ : DeltaRing p D) (V : Prism p D) (k : Hom W V), V.IsBounded ∧
        V.ideal = P.ideal.map (algebraMap A D) ∧ k.toRingHom.comp (algebraMap T E) =
          algebraMap T D := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have hf' : IsDeltaMap p (algebraMap A B) := f.isDeltaMap
  have hg' : IsDeltaMap p (algebraMap A C) := g.isDeltaMap
  let := tensorProduct p hf' hg'
  let T := B ⊗[A] C
  let D := Algebra.TensorProduct.adicCompletion P.idealOfDefinition B C
  have hi : IsDeltaMap p (algebraMap B T) := isDeltaMap_includeLeft_tensorProduct hf' hg'
  have hJ : Q.ideal.map (algebraMap B T) = P.ideal.map (algebraMap A T) := by
    rw [← f.map_ideal_eq, Ideal.map_map]
    rfl
  obtain ⟨E, _, _, _, W, hw, hI⟩ := ho.exists_isEnvelope.{u,u,u} hi hJ.le
  have how : W.IsOrientable := by
    rw [W.isOrientable_iff, hI]
    have := Q.isOrientable_iff.mp ho
    infer_instance
  obtain ⟨_, V, l, r, hv, _, hvI, hl, hr, he, -⟩ := f.exists_bounded_pushout.{u,u} g hb ho hg
  have ht : IsDeltaMap p (algebraMap T D) := by
    obtain ⟨q, ⟨hq, hql, hqr⟩, -⟩ := existsUnique_isDeltaMap_tensorProduct hf' hg'
      l.isDeltaMap r.isDeltaMap (by
        simpa only [comp_toRingHom, RingHom.algebraMap_toAlgebra] using congrArg toRingHom he)
    have hq' : q = algebraMap T D :=
      Algebra.TensorProduct.ringHom_ext (hql.trans hl) (hqr.trans hr)
    exact hq' ▸ hq
  have hle : (P.ideal.map (algebraMap A T)).map (algebraMap T D) ≤ V.ideal := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, hvI]
  have hn := P.natCast_mem_map_sup (show IsDeltaMap p (algebraMap A T) from hi.comp hf')
  exact ⟨E, _, _, _, W, hw, how, _, V, hw.lift hn _ ht hle, hv, hvI,
    hw.lift_comp_algebraMap hn _ ht hle⟩

end TauCeti.Prism.Hom
