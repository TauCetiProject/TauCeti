/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.AdicCompletion.Flat.Reduction
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.LocalRing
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

open DerivedDeRham DeltaRing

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

/-- Flatness at each finite level produces a bounded orientable prism on the completion. -/
theorem exists_bounded_prism {B T : Type*} [CommRing B] [CommRing T] [Algebra B T]
    [DeltaRing p B] {Q : Prism p B} (hb : Q.IsBounded) (ho : Q.IsOrientable)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ Q.idealOfDefinition ^ n)
      ((B ⧸ Q.idealOfDefinition ^ n) ⊗[B] T))
    {K : Ideal T} (hK : (Ideal.span {(p : B)} ⊔ Q.ideal).map (algebraMap B T) = K)
    [DeltaRing p (AdicCompletion K T)]
    (hδ : IsDeltaMap p (algebraMap B (AdicCompletion K T))) :
    ∃ U : Prism p (AdicCompletion K T), U.IsBounded ∧ U.IsOrientable ∧
      U.ideal = Q.ideal.map (algebraMap B (AdicCompletion K T)) := by
  obtain ⟨d⟩ := ho.nonempty_orientation
  obtain ⟨k, hk⟩ := Q.isBounded_iff_exists_forall_pow_mul_mem.mp hb
  unfold idealOfDefinition at hflat
  rw [d.ideal_eq] at hk hflat hK
  simp only [Ideal.mem_span_singleton] at hk
  subst K
  let L := Ideal.span {(p : B)} ⊔ Ideal.span {d.gen}
  let D := AdicCompletion (L.map (algebraMap B T)) T
  have hfg : L.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hc := AdicCompletion.isAdicComplete_self _ (hfg.map (algebraMap B T))
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq B T D] at hc
  have he : L.map (algebraMap B D) = Ideal.span {(p : D)} ⊔
      Ideal.span {algebraMap B D d.gen} := by
    simp only [L, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he] at hc
  have hr := d.isRegular.algebraMap_adicCompletion_of_flat_quotient hk hflat
  let U := ofIsDistinguished hr (d.isDistinguished.map hδ) .of_isAdicComplete
  have hI : U.ideal = Q.ideal.map (algebraMap B D) := by
    unfold U
    rw [ofIsDistinguished_ideal, d.ideal_eq, Ideal.map_span, Set.image_singleton]
  refine ⟨U, isBounded_of_flat_quotient hb hI.symm ?_,
    (Orientation.ofIsDistinguished _ _ _).isOrientable, hI⟩
  rw [d.ideal_eq]
  exact fun n ↦ Ideal.FG.flat_quotient_of_flat_quotient hfg (hflat n)

variable {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A]
  [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

/-- Base change along a flat prism map gives flat tensor products at each finite level. -/
theorem flat_quotient_tensorProduct (f : Hom P Q) (g : Hom P R) (hg : g.IsFlat)
    (n : ℕ) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    let S := B ⧸ (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n
    Module.Flat S (S ⊗[B] (B ⊗[A] C)) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let I := P.idealOfDefinition ^ n
  have hI : (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n = I.map (algebraMap A B) := by
    change Q.idealOfDefinition ^ n = _
    rw [Ideal.map_pow, RingHom.algebraMap_toAlgebra, f.map_idealOfDefinition]
  have : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] C) :=
    (isCompletelyFlatModule_iff.1 ((g.isFlat_iff.1 hg).of_pow_le (le_refl I))).2
  dsimp only
  rw [hI]
  let S := B ⧸ I.map (algebraMap A B)
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S C).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S C).symm)

end Hom

end TauCeti.Prism
