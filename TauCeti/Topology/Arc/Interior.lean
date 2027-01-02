/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import TauCeti.Topology.Arc.Basic
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Arcs have empty interior

In a real normed affine space of dimension at least two, an arc has empty interior
(`TauCeti.IsArcBetween.interior_eq_empty`): a point other than the ends cuts the arc into two closed
pieces, but does not cut a ball around it. The corresponding statement for Jordan curves in a real
normed space is `TauCeti.IsJordanCurve.interior_eq_empty`.

It follows that a path which passes through every point of a set with nonempty interior is not
injective (`Path.not_surjective_of_injective`). This is Netto's theorem that a square is not a
continuous bijective image of an interval. In contrast, `TauCeti.exists_surjective_path` gives paths
that pass through every point of a cube.

## References

* E. Netto, *Beitrag zur Mannigfaltigkeitslehre*, J. Reine Angew. Math. 86 (1879), 263–268.
-/

public section

open Function Metric Set

variable {E P : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P]
  [NormedAddTorsor E P]

/-- **An arc in a real normed affine space of dimension at least two has empty interior.** -/
theorem TauCeti.IsArcBetween.interior_eq_empty (hE : 1 < Module.rank ℝ E) {x y : P} {σ : Set P}
    (h : IsArcBetween x y σ) : interior σ = ∅ := by
  by_contra! hne
  -- The arc without its ends is dense in the arc, so it has a point `z` in the interior.
  obtain ⟨p, hp⟩ := hne
  obtain ⟨z, hz, hzσ, hzxy⟩ := mem_closure_iff.1 (h.closure_sdiff.symm.subset (interior_subset hp))
    _ isOpen_interior hp
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hzxy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨σ₁, σ₂, h₁, h₂, hunion, hinter⟩ := h.exists_split hzσ hzxy.1 hzxy.2
  -- Both pieces of the arc accumulate at `z`, so they meet the punctured ball, which is connected.
  obtain ⟨a, har, ha, hane⟩ := mem_closure_iff.1 (h₁.closure_sdiff.symm.subset h₁.right_mem)
    _ isOpen_ball (mem_ball_self hr)
  obtain ⟨b, hbr, hb, hbne⟩ := mem_closure_iff.1 (h₂.closure_sdiff.symm.subset h₂.left_mem)
    _ isOpen_ball (mem_ball_self hr)
  obtain ⟨c, hc, hc'⟩ := isPreconnected_closed_iff.1
    (isConnected_ball_sdiff_singleton hE z hr).isPreconnected σ₁ σ₂ h₁.isClosed h₂.isClosed
    (hunion ▸ sdiff_subset.trans (hball.trans interior_subset))
    ⟨a, ⟨har, fun haz ↦ hane (.inr haz)⟩, ha⟩ ⟨b, ⟨hbr, fun hbz ↦ hbne (.inl hbz)⟩, hb⟩
  exact hc.2 (hinter.subset hc')

/-- **Netto's theorem.** Let `X` be a space with a continuous injective map to a real normed affine
space of dimension at least two whose range has nonempty interior, such as a square. No injective
path passes through every point of `X`. -/
theorem Path.not_surjective_of_injective {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (hE : 1 < Module.rank ℝ E) {f : X → P} (hf : Continuous f) (hfi : Injective f)
    (hint : (interior (range f)).Nonempty) (hγ : Injective γ) : ¬ Surjective γ := fun hs ↦ by
  have h := (TauCeti.isArcBetween_range hγ).image hf.continuousOn hfi.injOn
  rw [hs.range_eq, image_univ] at h
  exact hint.ne_empty (h.interior_eq_empty hE)
