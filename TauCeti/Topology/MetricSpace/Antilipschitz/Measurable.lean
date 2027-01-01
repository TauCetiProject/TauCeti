/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

/-!
# Measurability of the bi-Lipschitz condition

Let `F` be a space of maps `α → β` with continuous evaluation, such as `C(α, β)` for `α` locally
compact. This file shows that the pairs `(s, f)` of a compact set `s ⊆ α` and a Lipschitz map
`f : F` that is antilipschitz on `s`, for some unspecified constants, form a Borel set. For fixed
constants these pairs form a closed set
(`TauCeti.isClosed_setOfPred_antilipschitzWith_domRestrict`), and it suffices to let the constants
range over the natural numbers.

## Main results

* `TauCeti.measurableSet_setOfPred_lipschitzWith_and_antilipschitzWith_domRestrict`: the pairs of a
  compact set and a Lipschitz map that is antilipschitz on it form a measurable set.
-/

public section

open Set TopologicalSpace
open scoped NNReal

namespace TauCeti

/-- For maps with continuous evaluation, the pairs `(s, f)` of a compact set `s` and a Lipschitz
map `f` that is antilipschitz on `s` form a measurable set. -/
theorem measurableSet_setOfPred_lipschitzWith_and_antilipschitzWith_domRestrict
    {α β F : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [FunLike F α β]
    [TopologicalSpace F] [ContinuousEval F α β] [MeasurableSpace (Compacts α × F)]
    [OpensMeasurableSpace (Compacts α × F)] :
    MeasurableSet {p : Compacts α × F | (∃ C : ℝ≥0, LipschitzWith C p.2) ∧
      ∃ L : ℝ≥0, AntilipschitzWith L ((p.1 : Set α).domRestrict p.2)} := by
  have hC (f : F) : (∃ C : ℝ≥0, LipschitzWith C f) ↔ ∃ C : ℕ, LipschitzWith C f :=
    ⟨fun ⟨C, h⟩ ↦ (exists_nat_ge C).imp fun _ hn ↦ h.weaken hn, fun ⟨C, h⟩ ↦ ⟨C, h⟩⟩
  have hL (p : Compacts α × F) :
      (∃ L : ℝ≥0, AntilipschitzWith L ((p.1 : Set α).domRestrict p.2)) ↔
        ∃ L : ℕ, AntilipschitzWith L ((p.1 : Set α).domRestrict p.2) :=
    ⟨fun ⟨L, h⟩ ↦ (exists_nat_ge L).imp fun _ hn x y ↦ (h x y).trans (by gcongr),
      fun ⟨L, h⟩ ↦ ⟨L, h⟩⟩
  simp only [hC, hL, ofPred_and, ofPred_exists]
  exact (MeasurableSet.iUnion fun C : ℕ ↦ ((isClosed_setOfPred_lipschitzWith (C : ℝ≥0)).preimage
      (continuous_coeFun.comp continuous_snd)).measurableSet).inter
    (.iUnion fun L : ℕ ↦ (isClosed_setOfPred_antilipschitzWith_domRestrict (L : ℝ≥0)).measurableSet)

end TauCeti
