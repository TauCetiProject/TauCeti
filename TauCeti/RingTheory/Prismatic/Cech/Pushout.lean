/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.TensorProduct.Basic
public import TauCeti.RingTheory.Prismatic.Cech.Basic
public import TauCeti.RingTheory.Prismatic.Flat.Basic
import TauCeti.RingTheory.DeltaRing.TensorProduct.Completion
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Prismatic.Bounded.Basic
import TauCeti.RingTheory.Prismatic.Bounded.Flat
import TauCeti.RingTheory.Prismatic.Flat.TensorProduct

/-!
# Pushouts of bounded prisms along flat maps

Let `(A, I) → (B, J)` be a map to a bounded prism and `(A, I) → (C, K)` a flat map of prisms. The
`(p, I)`-adic completion of `B ⊗[A] C` is a bounded prism, and it is the pushout of the two maps
among bounded prisms.

Flatness modulo each power of `(p, I)` survives base change from `A` to `B`, although `B ⊗[A] C`
need not be flat over `B`. Consequently the completion has no `J`-torsion, and its quotient by the
extension of `J` has bounded `p`-power torsion. The universal property is that of the
completed tensor product of `δ`-rings.

## Main results

* `TauCeti.Prism.Hom.exists_bounded_pushout`: the prism structure and its universal property.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u w

namespace TauCeti.Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

variable {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A]
  [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

/-- **Bounded pushout along a flat map.** Let `f : (A, I) → (B, J)` be a map to a bounded prism, not
assumed flat, and `g : (A, I) → (C, K)` a flat map of prisms. The `(p, I)`-adic completion `D` of
`B ⊗[A] C` carries a `δ`-structure for which `B ⊗[A] C → D` is a `δ`-map, and `(D, I D)` is a
bounded prism, orientable if `(B, J)` is. With the maps `f.cechLeft g` and `f.cechRight g` it is the
pushout of `f` and `g` among bounded prisms. -/
theorem exists_bounded_pushout (f : Hom P Q) (g : Hom P R) (hb : Q.IsBounded) (hg : g.IsFlat) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := tensorProduct p f.isDeltaMap_algebraMap g.isDeltaMap_algebraMap
    let D := P.idealOfDefinition.CompletedTensorProduct B C
    ∃ (_ : DeltaRing p D) (U : Prism p D) (i : Hom Q U) (j : Hom R U),
      U.IsBounded ∧ (Q.IsOrientable → U.IsOrientable) ∧ U.ideal = P.ideal.map (algebraMap A D) ∧
      i.toRingHom = (f.cechLeft g).toRingHom ∧ j.toRingHom = (f.cechRight g).toRingHom ∧
      i.comp f = j.comp g ∧ IsDeltaMap p (algebraMap (B ⊗[A] C) D) ∧
      ∀ {E : Type w} [CommRing E] [DeltaRing p E] (V : Prism p E), V.IsBounded →
        ∀ (a : Hom Q V) (b : Hom R V), a.comp f = b.comp g →
          ∃! q : Hom U V, q.comp i = a ∧ q.comp j = b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have hf' : IsDeltaMap p (algebraMap A B) := f.isDeltaMap_algebraMap
  have hg' : IsDeltaMap p (algebraMap A C) := g.isDeltaMap_algebraMap
  let := tensorProduct p hf' hg'
  let J := P.idealOfDefinition
  let T := B ⊗[A] C
  let D := J.CompletedTensorProduct B C
  let φ := algebraMap T D
  have hK : Q.idealOfDefinition.map (algebraMap B T) = J.map (algebraMap A T) := by
    rw [← f.map_idealOfDefinition_algebraMap (RingHom.algebraMap_toAlgebra _).symm,
      Ideal.map_algebraMap_map_algebraMap]
  have hp : (p : T) ∈ J.map (algebraMap A T) := by
    rw [← hK, idealOfDefinition, Ideal.map_sup, Ideal.map_span_natCast]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hc : IsDeltaMap p φ := isDeltaMap_algebraMap_adicCompletion hp
  let l : B →+* D := φ.comp includeLeftRingHom
  let r : C →+* D := φ.comp includeRight.toRingHom
  have hl : IsDeltaMap p l := hc.comp (isDeltaMap_includeLeft_tensorProduct hf' hg')
  have hBD : algebraMap B D = l := J.algebraMap_completedTensorProduct_left B C
  obtain ⟨U, hu, hou, hI⟩ :=
    hb.exists_prism_adicCompletion (hg.flat_quotient_tensorProduct f) hK (hBD ▸ hl)
  have hI' : U.ideal = P.ideal.map (algebraMap A D) := by
    rw [hI, ← f.map_ideal_algebraMap (RingHom.algebraMap_toAlgebra _).symm,
      Ideal.map_algebraMap_map_algebraMap]
  have hcomm : l.comp f.toRingHom = r.comp g.toRingHom := RingHom.ext fun a ↦ by
    simpa [l, r, φ, T, D, J] using f.cechLeft_map_eq_cechRight_map g a
  let i : Hom Q U := ⟨l, hl, (hBD ▸ hI).ge⟩
  let j := Hom.ofComp g (i.comp f) r
    (hc.comp (isDeltaMap_includeRight_tensorProduct hf' hg'))
    (hcomm.symm.trans (comp_toRingHom i f).symm)
  have hj : j.toRingHom = r := ofComp_toRingHom ..
  refine ⟨inferInstance, U, i, j, hu, hou, hI', RingHom.ext fun b ↦ (cechLeft_apply f g b).symm,
    hj.trans (RingHom.ext fun c ↦ (cechRight_apply f g c).symm), (ofComp_comp ..).symm, hc, ?_⟩
  intro E _ _ V hV a b hab
  have := hV.isAdicComplete
  have hfg : J.FG := (Submodule.fg_span_singleton _).sup P.fg_ideal
  have hle : J.map (a.toRingHom.comp f.toRingHom) ≤ Ideal.span {(p : E)} ⊔ V.ideal := by
    rw [← Ideal.map_map, f.map_idealOfDefinition, a.map_idealOfDefinition]
  obtain ⟨q, ⟨hq, hqa, hqb⟩, huniq⟩ := existsUnique_isDeltaMap_completedTensorProduct hfg hf' hg' hp
    a.isDeltaMap b.isDeltaMap (by
      simpa only [comp_toRingHom, RingHom.algebraMap_toAlgebra] using congrArg toRingHom hab) hle
  refine ⟨Hom.ofComp i a q hq hqa, ⟨ofComp_comp .., Hom.ext ?_⟩, fun t ht ↦ Hom.ext ?_⟩
  · rw [comp_toRingHom, ofComp_toRingHom, hj]
    exact hqb
  · rw [ofComp_toRingHom]
    exact huniq _ ⟨t.isDeltaMap, (comp_toRingHom t i).symm.trans (congrArg toRingHom ht.1),
      (congrArg t.toRingHom.comp hj).symm.trans <|
        (comp_toRingHom t j).symm.trans (congrArg toRingHom ht.2)⟩

end Hom

end TauCeti.Prism
