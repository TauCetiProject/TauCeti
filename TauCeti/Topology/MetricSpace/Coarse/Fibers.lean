/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Embedding
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Uniform local finiteness and fibers of coarse embeddings

Uniform local finiteness can fail to descend along a coarse equivalence. For a coarse
embedding into a uniformly locally finite space, the exact obstruction is the lack of
a common finite bound on the sizes of the fibers.
-/

public section

open Set

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Uniform local finiteness descends along bornologous maps with uniformly bounded
fiber cardinalities. Each source ball is covered by the fibers over a target ball. -/
theorem IsUniformlyLocallyFinite.of_bornologous (h : IsUniformlyLocallyFinite Y)
    (hf : Bornologous f) {m : ℕ} (hm : ∀ y, (f ⁻¹' {y}).encard ≤ m) :
    IsUniformlyLocallyFinite X := by
  refine isUniformlyLocallyFinite_iff.mpr fun r => ?_
  obtain ⟨s, hs⟩ := bornologous_iff.mp hf r
  obtain ⟨n, hn⟩ := isUniformlyLocallyFinite_iff.mp h s
  refine ⟨n * m, fun x => ?_⟩
  have ht := h.finite_closedBall (f x) s
  have hsub : closedBall x r ⊆ ⋃ y ∈ ht.toFinset, f ⁻¹' {y} := by
    intro z hz
    exact mem_iUnion₂.mpr ⟨f z, ht.mem_toFinset.mpr (mem_closedBall.mpr
      (hs z x (mem_closedBall.mp hz))), rfl⟩
  refine (encard_le_encard hsub).trans ((ht.toFinset.set_encard_biUnion_le
    (fun y => f ⁻¹' {y})).trans ?_)
  calc
    _ ≤ ∑ _y ∈ ht.toFinset, (m : ENat) := Finset.sum_le_sum fun y _ => hm y
    _ = (closedBall (f x) s).encard * m := by
      rw [Finset.sum_const, nsmul_eq_mul, ht.encard_eq_coe_toFinset_card]
    _ ≤ ↑(n * m : ℕ) := by rw [Nat.cast_mul]; exact mul_le_mul_left (hn (f x)) _

/-- A coarse embedding into a uniformly locally finite space has uniformly locally finite
source exactly when its fibers have uniformly bounded cardinality. -/
theorem IsCoarseEmbedding.isUniformlyLocallyFinite_iff_encard_fiber_le (hf : IsCoarseEmbedding f)
    (h : IsUniformlyLocallyFinite Y) :
    IsUniformlyLocallyFinite X ↔ ∃ m : ℕ, ∀ y, (f ⁻¹' {y}).encard ≤ m := by
  refine ⟨fun hx => ?_, fun ⟨_, hm⟩ => h.of_bornologous hf.bornologous hm⟩
  obtain ⟨r, hr⟩ := hf.exists_dist_le 0
  obtain ⟨m, hm⟩ := isUniformlyLocallyFinite_iff.mp hx r
  refine ⟨m, fun y => ?_⟩
  rcases (f ⁻¹' {y}).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  refine (encard_le_encard ?_).trans (hm x)
  intro z hz
  exact mem_closedBall.mpr (hr z x (by rw [show f z = y from hz, show f x = y from hx,
    dist_self]))

end Metric
