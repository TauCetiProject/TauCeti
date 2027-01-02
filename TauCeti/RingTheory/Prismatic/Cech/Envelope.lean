/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompletedTensorProduct
public import TauCeti.RingTheory.DeltaRing.TensorProduct.Basic
public import TauCeti.RingTheory.Prismatic.Envelope.Basic
public import TauCeti.RingTheory.Prismatic.Flat.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Prismatic.Cech.Pushout

/-!
# The prismatic envelope of a tensor product and its completion

For maps of prisms `(A, I) → (B, J)` and `(A, I) → (C, K)`, the pushout in all prisms is the
prismatic envelope of the `δ`-ring `B ⊗[A] C`, while the pushout in bounded prisms is its
`(p, I)`-adic completion (`TauCeti.Prism.Hom.exists_bounded_pushout`). This file constructs the
comparison map from the first to the second.

## Main results

* `TauCeti.Prism.Hom.exists_isEnvelope_tensorProduct_hom_completedTensorProduct`: the comparison
  map.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 3.12.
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

/-- Let `f : (A, I) → (B, J)` and `g : (A, I) → (C, K)` be maps of prisms, with `(B, J)` bounded and
orientable and `g` flat. The `δ`-ring `B ⊗[A] C` has a prismatic envelope for the extension of `I`,
and this envelope maps, compatibly with the maps from `B ⊗[A] C`, to the bounded prism on the
`(p, I)`-adic completion of `B ⊗[A] C`. The envelope is not claimed to be bounded, nor the map to be
an isomorphism. -/
theorem exists_isEnvelope_tensorProduct_hom_completedTensorProduct
    (f : Hom P Q) (g : Hom P R) (hb : Q.IsBounded)
    (ho : Q.IsOrientable) (hg : g.IsFlat) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := tensorProduct p f.isDeltaMap_algebraMap g.isDeltaMap_algebraMap
    let T := B ⊗[A] C
    let D := P.idealOfDefinition.CompletedTensorProduct B C
    ∃ (E : Type u) (_ : CommRing E) (_ : DeltaRing p E) (_ : Algebra T E) (W : Prism p E),
      IsEnvelope.{u,u,u} (P.ideal.map (algebraMap A T)) W ∧ W.IsOrientable ∧
      ∃ (_ : DeltaRing p D) (V : Prism p D) (k : Hom W V), V.IsBounded ∧
        V.ideal = P.ideal.map (algebraMap A D) ∧ k.toRingHom.comp (algebraMap T E) =
          algebraMap T D := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have hf' : IsDeltaMap p (algebraMap A B) := f.isDeltaMap_algebraMap
  have hg' : IsDeltaMap p (algebraMap A C) := g.isDeltaMap_algebraMap
  let := tensorProduct p hf' hg'
  let T := B ⊗[A] C
  let D := P.idealOfDefinition.CompletedTensorProduct B C
  have hB : algebraMap B T = includeLeftRingHom := by
    rw [algebraMap_def, Algebra.algebraMap_self, RingHom.comp_id]
  have hi : IsDeltaMap p (algebraMap B T) := hB ▸ isDeltaMap_includeLeft_tensorProduct hf' hg'
  have hJ : Q.ideal.map (algebraMap B T) = P.ideal.map (algebraMap A T) := by
    rw [← f.map_ideal_algebraMap (RingHom.algebraMap_toAlgebra _).symm,
      Ideal.map_algebraMap_map_algebraMap]
  obtain ⟨E, _, _, _, W, hw, hI⟩ := ho.exists_isEnvelope.{u,u,u} hi hJ.le
  have how : W.IsOrientable := by
    rw [W.isOrientable_iff, hI]
    have := Q.isOrientable_iff.mp ho
    infer_instance
  obtain ⟨_, V, _, _, hv, _, hvI, _, _, _, ht, -⟩ :=
    f.exists_bounded_pushout.{u,u,u} g hb hg
  have hle : (P.ideal.map (algebraMap A T)).map (algebraMap T D) ≤ V.ideal := by
    rw [Ideal.map_algebraMap_map_algebraMap, hvI]
  have hAT : IsDeltaMap p (algebraMap A T) :=
    IsScalarTower.algebraMap_eq A B T ▸ hi.comp hf'
  have hn := P.natCast_mem_map_sup hAT
  exact ⟨E, _, _, _, W, hw, how, _, V, hw.lift hn _ ht hle, hv, hvI,
    hw.lift_comp_algebraMap hn _ ht hle⟩

end TauCeti.Prism.Hom
