/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Infima in `[0, ∞]` of sets of positive real numbers

A constant in an inequality is often defined as the infimum in `ℝ≥0∞` of the admissible real
constants, with value `∞` when there are none. If the admissible constants form a closed upper set
of positive reals, the infimum is itself admissible as soon as it is finite, and
`ENNReal.biInf_ofReal_le_ofReal_iff` reads off the admissible constants from it.
-/

public section

open Set

/-- The infimum in `[0, ∞]` of a closed set of positive real numbers that contains every number
above one of its elements is at most `K` exactly when `K` belongs to the set. For the empty set
both sides are false. -/
theorem ENNReal.biInf_ofReal_le_ofReal_iff {S : Set ℝ} (hc : IsClosed S) (hup : IsUpperSet S)
    (hpos : ∀ K ∈ S, 0 < K) {K : ℝ} :
    (⨅ K' ∈ S, ENNReal.ofReal K') ≤ ENNReal.ofReal K ↔ K ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le K h⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at h
  have hb : BddBelow S := ⟨0, fun K hK ↦ (hpos K hK).le⟩
  have hmem : sInf S ∈ S := hc.csInf_mem hne hb
  refine hup ?_ hmem
  have hle : ENNReal.ofReal (sInf S) ≤ ⨅ K' ∈ S, ENNReal.ofReal K' :=
    le_iInf₂ fun K' hK' ↦ ENNReal.ofReal_le_ofReal (csInf_le hb hK')
  exact (ENNReal.ofReal_le_ofReal_iff'.1 (hle.trans h)).resolve_right (hpos _ hmem).not_ge
