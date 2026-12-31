/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Closed half-lines

For points `a` and `u` of a real vector space, `TauCeti.halfLine a u` is the set
`{a + t u | 0 ≤ t}`: the closed half-line from `a` in the direction `u`, or the point `a` when
`u = 0`.

## Main results

* `TauCeti.isClosed_halfLine`: in a Hausdorff topological vector space, `halfLine a u` is closed.
* `TauCeti.halfLine_zero_union_halfLine_zero_neg`: the line `ℝu` is the union of the half-lines from
  `0` in the directions `u` and `-u`.
-/

public section

open Set

namespace TauCeti

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {a u x : E}

/-- The closed half-line `{a + t u | 0 ≤ t}` from `a` in the direction `u`. For `u = 0` this is the
point `a`. -/
def halfLine (a u : E) : Set E :=
  (fun t : ℝ ↦ a + t • u) '' Ici 0

/-- The defining formula of `TauCeti.halfLine`. -/
theorem halfLine_def (a u : E) : halfLine a u = (fun t : ℝ ↦ a + t • u) '' Ici 0 := by
  rw [halfLine]

/-- A point is on the half-line from `a` in the direction `u` when it is `a + t • u` with
`0 ≤ t`. -/
@[simp]
theorem mem_halfLine : x ∈ halfLine a u ↔ ∃ t : ℝ, 0 ≤ t ∧ a + t • u = x := by
  simp only [halfLine_def, mem_image, mem_Ici]

/-- The half-line from `a` in the direction `u` contains `a + t • u` for `0 ≤ t`. -/
theorem add_smul_mem_halfLine (a u : E) {t : ℝ} (ht : 0 ≤ t) : a + t • u ∈ halfLine a u :=
  mem_halfLine.2 ⟨t, ht, rfl⟩

/-- A half-line contains its initial point. -/
theorem left_mem_halfLine (a u : E) : a ∈ halfLine a u :=
  mem_halfLine.2 ⟨0, le_rfl, by simp⟩

/-- The half-line in the direction `0` is a point. -/
@[simp]
theorem halfLine_zero_right (a : E) : halfLine a 0 = {a} := by
  simp [halfLine_def, nonempty_Ici.image_const]

/-- The line `ℝu` is the union of the half-lines from `0` in the directions `u` and `-u`. -/
theorem halfLine_zero_union_halfLine_zero_neg (u : E) :
    halfLine 0 u ∪ halfLine 0 (-u) = (ℝ ∙ u : Set E) := by
  ext x
  simp only [mem_union, mem_halfLine, zero_add, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
    · exact ⟨t, rfl⟩
    · exact ⟨-t, by simp⟩
  · rintro ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact .inl ⟨t, ht, rfl⟩
    · exact .inr ⟨-t, neg_nonneg.2 ht, by simp⟩

end Module

/-- A half-line is closed. -/
theorem isClosed_halfLine {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] (a u : E) :
    IsClosed (halfLine a u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [halfLine_def]
    exact (isClosedEmbedding_add_smul_left a hu).isClosedMap _ isClosed_Ici

end TauCeti
