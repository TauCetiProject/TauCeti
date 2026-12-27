/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TensorProduct.Defs
public import TauCeti.RingTheory.DeltaRing.TensorProduct
public import TauCeti.RingTheory.DeltaRing.DerivedComplete
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Maps out of completed tensor products of δ-rings

Compatible δ-maps to a complete target extend uniquely to the completed tensor product
when the ideal of completion contains the prime and maps into the target ideal.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct


universe u w

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]

/-- The universal property of the completed tensor product for continuous δ-maps. -/
theorem existsUnique_tensor_lift [Algebra A B] [Algebra A C]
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

end TauCeti.DeltaRing
