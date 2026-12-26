/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Cech
public import TauCeti.RingTheory.Prismatic.Flat
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Flat.Reduction
import TauCeti.RingTheory.DeltaRing.DerivedComplete
import TauCeti.RingTheory.DeltaRing.TensorProduct
import TauCeti.RingTheory.Flat.CompletelyFlat.Quotient
import TauCeti.RingTheory.Prismatic.Bounded
import TauCeti.RingTheory.Prismatic.Flat.Bounded
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Completed tensor products of prisms

Let `(A, I) → (B, IB)` be a map to an orientable bounded prism. For a flat map of
prisms `(A, I) → (C, IC)`, the classical `(p, I)`-adic completion of `B ⊗[A] C` is a
bounded prism. It represents pairs of compatible prism maps into bounded prisms.

Flatness after reduction modulo each power of `(p, I)` survives base change from `A` to
`B`. Consequently a generator of `IB` stays regular on the completed tensor product,
and the quotient by this generator has bounded `p`-power torsion. The mapping property
follows from those of the tensor product of δ-rings and of classical completion.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Corollary 3.12.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u w

namespace TauCeti.Prism

open DeltaRing DerivedDeRham

variable {p : ℕ} [Fact p.Prime]

private theorem exists_bounded_prism {B T : Type*} [CommRing B] [CommRing T] [Algebra B T]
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
  exact fun n ↦ AdicCompletion.flat_quotient_of_flat_quotient hfg (hflat n)

variable {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A]
  [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

private theorem flat_quotient_tensorProduct (f : Hom P Q) (g : Hom P R) (hg : g.IsFlat)
    (n : ℕ) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    let S := B ⧸ (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n
    Module.Flat S (S ⊗[B] (B ⊗[A] C)) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let I := P.idealOfDefinition ^ n
  have hI : (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n = I.map (algebraMap A B) := by
    unfold I idealOfDefinition
    rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_span_natCast]
    exact congrArg (fun J ↦ (Ideal.span {(p : B)} ⊔ J) ^ n) f.map_ideal_eq.symm
  have : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] C) :=
    (isCompletelyFlatModule_iff.1 ((g.isFlat_iff.1 hg).of_pow_le (le_refl I))).2
  dsimp only
  rw [hI]
  let S := B ⧸ I.map (algebraMap A B)
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S C).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S C).symm)

private theorem existsUnique_tensor_lift [Algebra A B] [Algebra A C]
    (hf : IsDeltaMap p (algebraMap A B)) (hg : IsDeltaMap p (algebraMap A C))
    {J : Ideal A} (hJ : J.FG) (hp : (p : B ⊗[A] C) ∈ J.map (algebraMap A (B ⊗[A] C)))
    {E : Type w} [CommRing E] [DeltaRing p E] {L : Ideal E} [IsAdicComplete L E]
    {a : B →+* E} {b : C →+* E} (ha : IsDeltaMap p a) (hb : IsDeltaMap p b)
    (hab : a.comp (algebraMap A B) = b.comp (algebraMap A C))
    (hle : J.map (a.comp (algebraMap A B)) ≤ L) :
    letI := tensorProduct p hf hg
    letI := DeltaRing.adicCompletion hp
    let φ := algebraMap (B ⊗[A] C) (Algebra.TensorProduct.adicCompletion J B C)
    ∃! q : Algebra.TensorProduct.adicCompletion J B C →+* E, IsDeltaMap p q ∧
      q.comp (φ.comp includeLeftRingHom) = a ∧ q.comp (φ.comp includeRight.toRingHom) = b := by
  let := tensorProduct p hf hg
  let := DeltaRing.adicCompletion hp
  let T := B ⊗[A] C
  let K := J.map (algebraMap A T)
  let φ := algebraMap T (AdicCompletion K T)
  obtain ⟨k, ⟨hk, hka, hkb⟩, huniq⟩ :=
    existsUnique_isDeltaMap_tensorProduct hf hg ha hb hab
  have hK : K.map k ≤ L := by
    unfold K T
    rw [Ideal.map_map, algebraMap_def, ← RingHom.comp_assoc, hka]
    exact hle
  let q := AdicCompletion.liftOfComplete k hK
  have hq : q.comp φ = k := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap k hK)
  have hfg := hJ.map (algebraMap A T)
  have hD : IsDerivedComplete (K.map k) E :=
    (IsDerivedComplete.of_isAdicComplete (I := L) (M := E)).of_le hK
  refine ⟨q, ⟨isDeltaMap_of_comp_algebraMap_adicCompletion hfg hp
    (hq ▸ hD) (hq ▸ hk), ?_, ?_⟩, ?_⟩
  · exact (RingHom.comp_assoc _ _ _).symm.trans (by rw [hq, hka])
  · exact (RingHom.comp_assoc _ _ _).symm.trans (by rw [hq, hkb])
  rintro r ⟨hr, hra, hrb⟩
  have hrk : r.comp φ = k := huniq _ ⟨hr.comp (isDeltaMap_algebraMap_adicCompletion hp),
    (RingHom.comp_assoc _ _ _).trans hra, (RingHom.comp_assoc _ _ _).trans hrb⟩
  exact AdicCompletion.liftOfComplete_unique hfg k hK
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hrk]; exact hK) hrk

/-- **Bounded pushout along a flat map.** Given a map to an orientable bounded prism
`Q` and a flat map to `R`, the completed tensor product carries a bounded prism structure
with the expected ideal and the universal property for maps into bounded prisms.
We do not require the map to `Q` to be flat. -/
theorem exists_bounded_pushout (f : Hom P Q) (g : Hom P R)
    (hb : Q.IsBounded) (ho : Q.IsOrientable) (hg : g.IsFlat) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    let D := Algebra.TensorProduct.adicCompletion P.idealOfDefinition B C
    ∃ (_ : DeltaRing p D) (U : Prism p D) (i : Hom Q U) (j : Hom R U),
      U.IsBounded ∧ U.IsOrientable ∧ U.ideal = P.ideal.map (algebraMap A D) ∧
      i.toRingHom = (f.cechLeft g).toRingHom ∧ j.toRingHom = (f.cechRight g).toRingHom ∧
      i.comp f = j.comp g ∧
      ∀ {E : Type w} [CommRing E] [DeltaRing p E] (V : Prism p E), V.IsBounded →
        ∀ (a : Hom Q V) (b : Hom R V), a.comp f = b.comp g →
          ∃! q : Hom U V, q.comp i = a ∧ q.comp j = b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have hf' : IsDeltaMap p (algebraMap A B) := f.isDeltaMap
  have hg' : IsDeltaMap p (algebraMap A C) := g.isDeltaMap
  let := tensorProduct p hf' hg'
  let J := P.idealOfDefinition
  let T := B ⊗[A] C
  let D := Algebra.TensorProduct.adicCompletion J B C
  let φ := algebraMap T D
  have hK : (Ideal.span {(p : B)} ⊔ Q.ideal).map (algebraMap B T) = J.map (algebraMap A T) := by
    rw [← f.map_ideal_eq, ← Ideal.map_span_natCast f.toRingHom p, ← Ideal.map_sup, Ideal.map_map]
    rfl
  have hp : (p : T) ∈ J.map (algebraMap A T) := by
    rw [← hK, Ideal.map_sup, Ideal.map_span_natCast]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hc : IsDeltaMap p φ := isDeltaMap_algebraMap_adicCompletion hp
  have hl := hc.comp (isDeltaMap_includeLeft_tensorProduct hf' hg')
  obtain ⟨U, hu, hou, hI⟩ := exists_bounded_prism hb ho (flat_quotient_tensorProduct f g hg) hK hl
  have hI' : U.ideal = P.ideal.map (algebraMap A D) := by
    rw [hI, ← f.map_ideal_eq, Ideal.map_map]
    rfl
  let l : B →+* D := φ.comp includeLeftRingHom
  let r : C →+* D := φ.comp includeRight.toRingHom
  have hcomm : l.comp f.toRingHom = r.comp g.toRingHom :=
    congrArg (φ.comp ·) (includeLeftRingHom_comp_algebraMap (R := A) (A := B) (B := C))
  let i : Hom Q U := ⟨l, hl, hI.ge⟩
  let j : Hom R U := ⟨r, hc.comp (isDeltaMap_includeRight_tensorProduct hf' hg'), by
    rw [← g.map_ideal_eq, Ideal.map_map, ← hcomm, hI']
    exact le_rfl⟩
  refine ⟨inferInstance, U, i, j, hu, hou, hI', RingHom.ext ?_, RingHom.ext ?_, Hom.ext ?_, ?_⟩
  · exact fun b ↦ (cechLeft_apply f g b).symm
  · exact fun c ↦ (cechRight_apply f g c).symm
  · exact ((comp_toRingHom i f).trans hcomm).trans (comp_toRingHom j g).symm
  intro E _ _ V hV a b hab
  have := hV.isAdicComplete
  have hfg : J.FG := (Submodule.fg_span_singleton _).sup P.fg_ideal
  have hle : J.map (a.toRingHom.comp f.toRingHom) ≤ Ideal.span {(p : E)} ⊔ V.ideal := by
    rw [← Ideal.map_map, f.map_idealOfDefinition, a.map_idealOfDefinition]
  obtain ⟨q, ⟨hq, hqa, hqb⟩, huniq⟩ := existsUnique_tensor_lift hf' hg' hfg hp
    a.isDeltaMap b.isDeltaMap (by
      simpa only [comp_toRingHom, RingHom.algebraMap_toAlgebra] using congrArg toRingHom hab) hle
  have hqI : U.ideal.map q ≤ V.ideal := by
    rw [← i.map_ideal_eq, Ideal.map_map, show q.comp i.toRingHom = a.toRingHom from hqa]
    exact a.map_ideal_le
  refine ⟨⟨q, hq, hqI⟩, ⟨Hom.ext ?_, Hom.ext ?_⟩, fun t ht ↦ Hom.ext ?_⟩
  · exact (comp_toRingHom _ _).trans hqa
  · exact (comp_toRingHom _ _).trans hqb
  · exact huniq _ ⟨t.isDeltaMap, (comp_toRingHom t i).symm.trans (congrArg toRingHom ht.1),
      (comp_toRingHom t j).symm.trans (congrArg toRingHom ht.2)⟩

end Hom

end TauCeti.Prism
