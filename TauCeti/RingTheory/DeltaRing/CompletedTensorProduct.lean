/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.TensorProduct
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.DeltaRing.DerivedComplete
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Ideal.Maps

/-!
# Completed tensor products of delta rings

The p-adic completion of the tensor product of two delta algebras represents
compatible pairs of delta maps to a classically p-complete delta ring.
The source rings need not be complete, flat or p-torsion-free.
-/

public section

open TensorProduct

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {R A B T : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [DeltaRing p R] [DeltaRing p A] [DeltaRing p B] [DeltaRing p T]
  [IsAdicComplete (Ideal.span {(p : T)}) T]

/-- A delta map to a p-adically complete ring extends uniquely over p-adic completion. -/
theorem IsDeltaMap.existsUnique_adicCompletion {f : A →+* T} (hf : IsDeltaMap p f) :
    letI := adicCompletion (Ideal.mem_span_singleton_self (p : A))
    ∃! k : AdicCompletion (Ideal.span {(p : A)}) A →+* T,
      IsDeltaMap p k ∧ k.comp (algebraMap A _) = f := by
  let := adicCompletion (Ideal.mem_span_singleton_self (p : A))
  let g := AdicCompletion.liftOfComplete f (Ideal.map_span_natCast f p).le
  have hg : g.comp (algebraMap A _) = f :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f _)
  refine ⟨g, ⟨?_, hg⟩, fun k hk ↦ AdicCompletion.liftOfComplete_unique
    (Submodule.fg_span_singleton _) f (Ideal.map_span_natCast f p).le
    ((Ideal.map_span_natCast _ p).le.trans Ideal.span_natCast_le_comap) hk.2⟩
  refine isDeltaMap_of_comp_algebraMap_adicCompletion (Submodule.fg_span_singleton _)
    (Ideal.mem_span_singleton_self (p : A)) ?_ (hg.symm ▸ hf)
  rw [Ideal.map_span_natCast]
  exact IsDerivedComplete.of_isAdicComplete

variable [Algebra R A] [Algebra R B]
  (hA : IsDeltaMap p (algebraMap R A)) (hB : IsDeltaMap p (algebraMap R B))

local notation "S" => A ⊗[R] B
local notation "C" => AdicCompletion (Ideal.span {(p : S)}) S
local notation "ι" => algebraMap S C

/-- Compatible maps to a complete target extend uniquely to the completed tensor product. -/
theorem existsUnique_isDeltaMap_completedTensorProduct {f : A →+* T} {g : B →+* T}
    (hf : IsDeltaMap p f) (hg : IsDeltaMap p g)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) :
    letI := tensorProduct p hA hB
    letI := adicCompletion (Ideal.mem_span_singleton_self (p : S))
    ∃! k : C →+* T, IsDeltaMap p k ∧
      k.comp ((ι).comp Algebra.TensorProduct.includeLeftRingHom) = f ∧
      k.comp ((ι).comp Algebra.TensorProduct.includeRight.toRingHom) = g := by
  let := tensorProduct p hA hB
  let := adicCompletion (Ideal.mem_span_singleton_self (p : S))
  obtain ⟨a, ⟨ha, hal, har⟩, hau⟩ :=
    existsUnique_isDeltaMap_tensorProduct hA hB hf hg h
  obtain ⟨b, ⟨hb, hba⟩, hbu⟩ := ha.existsUnique_adicCompletion
  refine ⟨b, ⟨hb, ?_, ?_⟩, fun k hk ↦ hbu k ⟨hk.1, hau _ ⟨?_, ?_, ?_⟩⟩⟩
  · rwa [← RingHom.comp_assoc, hba]
  · rwa [← RingHom.comp_assoc, hba]
  · exact hk.1.comp (isDeltaMap_algebraMap_adicCompletion _)
  · rw [RingHom.comp_assoc, hk.2.1]
  · rw [RingHom.comp_assoc, hk.2.2]

end TauCeti.DeltaRing
