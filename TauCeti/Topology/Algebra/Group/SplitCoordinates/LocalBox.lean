/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Basic
public import TauCeti.Topology.Algebra.GroupAction.LocalBox.Basic
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups

/-!
# Local boxes with small split coordinates

A point with discrete stabilizer has a compact box on which the norm of
the split coordinates is at most one half.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

namespace SplitCoordinates

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

/-- Around a point with discrete stabilizer there is a box with
compact displacement range and small split coordinates. -/
theorem exists_localBox [IsTopologicalGroup G] [LocallyCompactSpace G]
    (z : X) [DiscreteTopology (MulAction.stabilizer G z)] :
    ∃ L : LocalBox G X, L.center = z ∧ L.K ∈ 𝓝 1 ∧ IsCompact L.U ∧
      ∀ g ∈ L.K, ‖C.coord g‖ ≤ 1 / 2 := by
  obtain ⟨M, hM, hm⟩ := exists_compact_mem_nhds (1 : G)
  have h₁ : {g : G | ‖C.ρ g - 1‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    (C.isEmbedding.continuous.sub continuous_const).norm.continuousAt.eventually
      (ge_mem_nhds (by simp))
  have h₂ : {g : G | ‖C.coord g‖ ≤ 1 / 2} ∈ 𝓝 1 :=
    C.continuous_coord.norm.continuousAt.eventually (ge_mem_nhds (by simp))
  have : NormSMulClass ℤ E :=
    ⟨fun n a ↦ by simpa only [Int.norm_cast_real] using norm_zsmul ℝ n a⟩
  have hp (g : G) (hg : ∀ n : ℕ, g ^ n ∈ M ∩ {y | ‖C.ρ y - 1‖ ≤ 1 / 2} ∩
      {y | ‖C.coord y‖ ≤ 1 / 2}) : g = 1 := by
    apply C.isEmbedding.injective
    rw [map_one]
    exact eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one fun n ↦ by
      rw [← map_pow]
      exact (hg n).1.2
  obtain ⟨L, hz, hk, hu⟩ := LocalBox.exists_of_discrete z (inter_mem (inter_mem hm h₁) h₂) hp
  have hsub : L.U ⊆ M := fun g hg ↦ (hu hg).1.1
  refine ⟨L, hz, hk, hM.of_isClosed_subset L.isClosed_U hsub, ?_⟩
  intro g hg
  have h : g / 1 ∈ L.U := L.div_mem 1 (mem_of_mem_nhds hk) g hg
  rw [div_one] at h
  exact (hu h).2

end SplitCoordinates
end TauCeti
