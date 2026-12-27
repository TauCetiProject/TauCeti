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
public import TauCeti.RingTheory.DeltaRing.TensorProduct.Completion
import TauCeti.RingTheory.Ideal.Maps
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

variable {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A]
  [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

/-- **Bounded pushout along a flat map.** Given a map to an orientable bounded prism
`Q` and a flat map to `R`, the completed tensor product carries a bounded prism structure
with the expected ideal and the universal property for maps into bounded prisms.
We do not require the map to `Q` to be flat. -/
theorem exists_bounded_pushout (f : Hom P Q) (g : Hom P R)
    (hb : Q.IsBounded) (ho : Q.IsOrientable) (hg : g.IsFlat) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := tensorProduct p (show IsDeltaMap p (algebraMap A B) from f.isDeltaMap)
      (show IsDeltaMap p (algebraMap A C) from g.isDeltaMap)
    let D := Algebra.TensorProduct.adicCompletion P.idealOfDefinition B C
    ∃ (_ : DeltaRing p D) (U : Prism p D) (i : Hom Q U) (j : Hom R U),
      U.IsBounded ∧ U.IsOrientable ∧ U.ideal = P.ideal.map (algebraMap A D) ∧
      i.toRingHom = (f.cechLeft g).toRingHom ∧ j.toRingHom = (f.cechRight g).toRingHom ∧
      i.comp f = j.comp g ∧ IsDeltaMap p (algebraMap (B ⊗[A] C) D) ∧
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
    change Q.idealOfDefinition.map (algebraMap B T) = _
    rw [← f.map_idealOfDefinition, ← RingHom.algebraMap_toAlgebra f.toRingHom,
      Ideal.map_algebraMap_map_algebraMap]
  have hp : (p : T) ∈ J.map (algebraMap A T) := by
    rw [← hK, Ideal.map_sup, Ideal.map_span_natCast]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hc : IsDeltaMap p φ := isDeltaMap_algebraMap_adicCompletion hp
  have hl := hc.comp (isDeltaMap_includeLeft_tensorProduct hf' hg')
  obtain ⟨U, hu, hou, hI⟩ := exists_bounded_prism hb ho (flat_quotient_tensorProduct f g hg) hK hl
  have hI' : U.ideal = P.ideal.map (algebraMap A D) := by
    have hfI : P.ideal.map (algebraMap A B) = Q.ideal := f.map_ideal_eq
    rw [hI, ← hfI, Ideal.map_algebraMap_map_algebraMap]
  let l : B →+* D := φ.comp includeLeftRingHom
  let r : C →+* D := φ.comp includeRight.toRingHom
  have hcomm : l.comp f.toRingHom = r.comp g.toRingHom :=
    congrArg (φ.comp ·) (includeLeftRingHom_comp_algebraMap (R := A) (A := B) (B := C))
  let i : Hom Q U := ⟨l, hl, hI.ge⟩
  let j : Hom R U := ⟨r, hc.comp (isDeltaMap_includeRight_tensorProduct hf' hg'), by
    rw [← g.map_ideal_eq, Ideal.map_map, ← hcomm, hI']
    exact le_rfl⟩
  refine ⟨inferInstance, U, i, j, hu, hou, hI', RingHom.ext ?_, RingHom.ext ?_, Hom.ext ?_, hc, ?_⟩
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
