/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Sequences
import TauCeti.Topology.Compactness.Compact

/-!
# Sigma-compactness of ordered pseudo-metrizable spaces

In a pseudo-metrizable setting, σ-compactness gives second countability, which Mathlib's
measurability of countable suprema (`Measurable.iSup`, `Measurable.sSup`) requires. Such state
spaces therefore need no separate countability hypothesis for those measurability arguments.

The main results are `TauCeti.isSigmaCompact_Ici_of_compactIccSpace`, giving σ-compactness of a
closed upper ray, and `TauCeti.sigmaCompactSpace_of_compactIccSpace`, giving σ-compactness of the
whole space. Both apply to pseudo-metrizable linearly ordered spaces with compact closed intervals.

## Implementation notes

If a sequence is cofinal above a point `a`, its compact intervals `Icc a (u n)` cover `Ici a`.
Otherwise every sequence has a strict upper bound, so every sequence in `Ici a` lies in a compact
closed interval. Mathlib's `IsCompact.tendsto_subseq` then makes the ray sequentially compact, and
`IsSeqCompact.isCompact` makes it compact. Order duality gives the same result for `Iic a`, whose
union with `Ici a` is the whole space; the two rays are combined by Tau Ceti's
`IsSigmaCompact.union`. The empty space is compact and needs no covering argument.
-/

public section

open Filter Set TopologicalSpace

namespace TauCeti

/-- Every closed upper ray in a pseudo-metrizable linearly ordered space with compact closed
intervals is σ-compact. -/
theorem isSigmaCompact_Ici_of_compactIccSpace {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [LinearOrder E] [CompactIccSpace E] (a : E) :
    IsSigmaCompact (Ici a) := by
  by_cases h : ∃ u : ℕ → E, ∀ x, ∃ n, x ≤ u n
  · obtain ⟨u, hu⟩ := h
    rw [← iUnion_Icc_eq_Ici_self_iff.2 fun x _ ↦ hu x]
    exact isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_Icc
  · push Not at h
    have hseq : IsSeqCompact (Ici a) := by
      intro u hu
      obtain ⟨b, hb⟩ := h u
      have hub (n : ℕ) : u n ∈ Icc a b := ⟨hu n, (hb n).le⟩
      obtain ⟨c, hc, φ, hφ, hlim⟩ := (isCompact_Icc (a := a) (b := b)).tendsto_subseq hub
      exact ⟨c, hc.1, φ, hφ, hlim⟩
    exact hseq.isCompact.isSigmaCompact

/-- A pseudo-metrizable linearly ordered space with compact closed intervals is σ-compact. -/
theorem sigmaCompactSpace_of_compactIccSpace (E : Type*) [TopologicalSpace E]
    [PseudoMetrizableSpace E] [LinearOrder E] [CompactIccSpace E] : SigmaCompactSpace E := by
  cases isEmpty_or_nonempty E with
  | inl _ => infer_instance
  | inr _ =>
    obtain ⟨a⟩ := ‹Nonempty E›
    have hIci : IsSigmaCompact (Ici a) := isSigmaCompact_Ici_of_compactIccSpace a
    have : PseudoMetrizableSpace Eᵒᵈ := inferInstanceAs (PseudoMetrizableSpace E)
    have hIic : IsSigmaCompact (Iic a) := by
      have h := isSigmaCompact_Ici_of_compactIccSpace (E := Eᵒᵈ) (OrderDual.toDual a)
      -- The upper ray of `OrderDual.toDual a` is definitionally the lower ray of `a`.
      exact h
    rw [← isSigmaCompact_univ_iff, ← Iic_union_Ici (a := a)]
    exact hIic.union hIci

end TauCeti
