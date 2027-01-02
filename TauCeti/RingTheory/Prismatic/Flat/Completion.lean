/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.IndZariski
public import TauCeti.RingTheory.Prismatic.Flat.Basic
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat.Completion
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.DeltaRing.Distinguished.LocalGenerator
import TauCeti.RingTheory.PicardGroup.Submodule
import TauCeti.RingTheory.Prismatic.Bounded.Basic
import TauCeti.RingTheory.Prismatic.Flat.Bounded

/-!
# Completing flat δ-algebras over a bounded prism, and local orientations

Let `(A, I)` be a bounded prism and `B` a `δ`-algebra over `A` which is `(p, I)`-completely
(faithfully) flat, for instance (faithfully) flat. The classical `(p, I)`-adic completion of `B`,
with its induced `δ`-structure, is the ring of a bounded prism which is (faithfully) flat over
`(A, I)`.

Applied to the ind-Zariski localization over which `I` acquires a distinguished generator, this
shows that every bounded prism `(A, I)` has a faithfully flat map to a bounded orientable prism.
The ideal `I` itself is only locally principal, and no generator is assumed.

## Main results

* `TauCeti.Prism.IsBounded.exists_hom_adicCompletion_isFlat`,
  `TauCeti.Prism.IsBounded.exists_hom_adicCompletion_isFaithfullyFlat`: the completion of a
  completely (faithfully) flat `δ`-algebra is a (faithfully) flat prism over `(A, I)`.
* `TauCeti.Prism.IsBounded.exists_indZariski_orientation`: the local orientation, on the completion
  of a faithfully flat ind-Zariski `δ`-algebra.
* `TauCeti.Prism.IsBounded.exists_hom_isFaithfullyFlat_isOrientable`: every bounded prism has a
  faithfully flat map to a bounded orientable prism.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemmas 3.1 and 3.7.
-/

public section

noncomputable section

universe u

namespace TauCeti.Prism

open DerivedDeRham DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}

section Algebra

variable {B : Type u} [CommRing B] [Algebra A B]

variable (P B) in
/-- The number `p` lies in the extension of `(p, I)` to an algebra `B` over a prism `(A, I)`. -/
theorem natCast_mem_map_span_natCast_sup :
    (p : B) ∈ (Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B) := by
  rw [← map_natCast (algebraMap A B)]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

variable (P B) in
/-- The completion of an algebra `B` over a prism `(A, I)` along the extension of `(p, I)` is
derived `(p, I)`-complete over `A`. -/
private theorem isDerivedComplete_adicCompletion_map :
    IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal)
      (AdicCompletion ((Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B)) B) :=
  (isDerivedComplete_adicCompletion ((Submodule.fg_span_singleton _).sup P.fg_ideal)).of_linearEquiv
    (AdicCompletion.mapAlgebraMapLinearEquiv _ B B)

variable [DeltaRing p B] (hf : IsDeltaMap p (algebraMap A B))

include hf in
/-- The structure map from `A` to the completion of a `δ`-algebra `B` is a `δ`-map. -/
private theorem isDeltaMap_algebraMap_adicCompletion_map :
    letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
    IsDeltaMap p (algebraMap A
      (AdicCompletion ((Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B)) B)) := by
  let := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
  rw [IsScalarTower.algebraMap_eq A B (AdicCompletion _ B)]
  exact (isDeltaMap_algebraMap_adicCompletion (P.natCast_mem_map_span_natCast_sup B)).comp hf

include hf in
/-- **Completions of completely flat `δ`-algebras are flat prisms.** Let `B` be a `δ`-algebra over a
bounded prism `(A, I)` which is `(p, I)`-completely flat. Its classical `(p, I)`-adic completion,
with the induced `δ`-structure, is the ring of a prism which is flat over `(A, I)`. That prism is
bounded (`TauCeti.Prism.Hom.IsFlat.isBounded`). -/
theorem IsBounded.exists_hom_adicCompletion_isFlat (hP : P.IsBounded)
    (h : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B)) :
    letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
    ∃ (Q : Prism p (AdicCompletion ((Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B)) B))
      (f : Hom P Q), f.toRingHom = algebraMap A _ ∧ f.IsFlat :=
  letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  (hP.exists_hom_isFlat_iff (isDeltaMap_algebraMap_adicCompletion_map hf)).2
    ⟨P.isDerivedComplete_adicCompletion_map B, (h.adicCompletion hk).of_iso
      (AdicCompletion.mapAlgebraMapLinearEquiv _ B B).toModuleIso⟩

include hf in
/-- **Completions of completely faithfully flat `δ`-algebras are faithfully flat prisms.** Let `B`
be a `δ`-algebra over a bounded prism `(A, I)` which is `(p, I)`-completely faithfully flat. Its
classical `(p, I)`-adic completion, with the induced `δ`-structure, is the ring of a prism which is
faithfully flat over `(A, I)`. That prism is bounded (`TauCeti.Prism.Hom.IsFlat.isBounded`). -/
theorem IsBounded.exists_hom_adicCompletion_isFaithfullyFlat (hP : P.IsBounded)
    (h : IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B)) :
    letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
    ∃ (Q : Prism p (AdicCompletion ((Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B)) B))
      (f : Hom P Q), f.toRingHom = algebraMap A _ ∧ f.IsFaithfullyFlat :=
  letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  (hP.exists_hom_isFaithfullyFlat_iff (isDeltaMap_algebraMap_adicCompletion_map hf)).2
    ⟨P.isDerivedComplete_adicCompletion_map B, (h.adicCompletion hk).of_iso
      (AdicCompletion.mapAlgebraMapLinearEquiv _ B B).toModuleIso⟩

end Algebra

/-- **Local orientations** (Bhatt and Scholze, Lemmas 3.1 and 3.7 (4)). For a bounded prism `(A, I)`
there are a faithfully flat ind-Zariski `δ`-algebra `B` over `A` and a distinguished `d ∈ B` with
`I B = (d)`, such that the classical `(p, I)`-adic completion of `B` is the ring of a bounded prism,
faithfully flat over `(A, I)` and oriented by the image of `d`. That image is distinguished and a
nonzerodivisor (`TauCeti.Prism.Orientation.isDistinguished`,
`TauCeti.Prism.Orientation.isRegular`). -/
theorem IsBounded.exists_indZariski_orientation (hP : P.IsBounded) :
    ∃ (B : Type u) (_ : CommRing B) (_ : DeltaRing p B) (_ : Algebra A B) (d : B),
      IsDeltaMap p (algebraMap A B) ∧ Algebra.IndZariski A B ∧ Module.FaithfullyFlat A B ∧
      P.ideal.map (algebraMap A B) = Ideal.span {d} ∧ IsDistinguished p d ∧
      letI := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
      ∃ (Q : Prism p (AdicCompletion ((Ideal.span {(p : A)} ⊔ P.ideal).map (algebraMap A B)) B))
        (f : Hom P Q) (o : Orientation Q), f.toRingHom = algebraMap A _ ∧ f.IsFaithfullyFlat ∧
          Q.IsBounded ∧ o.gen = algebraMap B _ d := by
  obtain ⟨B, _, _, _, d, hf, hind, hflat, -, -, hd, hdist⟩ :=
    exists_indZariski_isDistinguished P.natCast_mem_jacobson P.ideal_le_jacobson
      (fun m _ ↦ P.ideal.exists_isPrincipal_map_localizationAway m) P.natCast_mem_sup
  -- `I C` is generated by the image of `d` in every `B`-algebra `C`
  have hC (C : Type u) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
      P.ideal.map (algebraMap A C) = Ideal.span {algebraMap B C d} := by
    rw [IsScalarTower.algebraMap_eq A B C, ← Ideal.map_map, hd, Ideal.map_span,
      Set.image_singleton]
  let := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
  obtain ⟨Q, f, hfB, hff⟩ := hP.exists_hom_adicCompletion_isFaithfullyFlat hf
    (isCompletelyFaithfullyFlatModule_of_faithfullyFlat _)
  refine ⟨B, _, _, _, d, hf, hind, hflat, hd, hdist, Q, f, ⟨algebraMap B _ d, ?_⟩, hfB, hff,
    hff.isFlat.isBounded hP, rfl⟩
  rw [← f.map_ideal_eq, hfB]
  exact hC _

/-- **Bounded prisms are orientable flat-locally** (Bhatt and Scholze, Lemma 3.7 (4)). Every bounded
prism has a faithfully flat map to a bounded orientable prism. -/
theorem IsBounded.exists_hom_isFaithfullyFlat_isOrientable (hP : P.IsBounded) :
    ∃ (B : Type u) (_ : CommRing B) (_ : DeltaRing p B) (Q : Prism p B) (f : Hom P Q),
      f.IsFaithfullyFlat ∧ Q.IsBounded ∧ Q.IsOrientable := by
  obtain ⟨B, _, _, _, d, -, -, -, -, -, Q, f, o, -, hf, hQ, -⟩ := hP.exists_indZariski_orientation
  let := adicCompletion (P.natCast_mem_map_span_natCast_sup B)
  exact ⟨_, _, _, Q, f, hf, hQ, o.isOrientable⟩

end TauCeti.Prism
