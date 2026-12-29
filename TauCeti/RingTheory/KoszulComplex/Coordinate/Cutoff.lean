/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Restriction
public import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Geometry.Manifold.Algebra.LocalSolution

/-!
# Cutoffs equal to one on the common kernel

A `Cutoff` is a smooth ambient function equal to one on the common kernel and
supported inside the open domain. On a Lindelöf normed space with smooth bumps,
such a function exists whenever the domain contains the whole kernel. For extension
by a chosen cutoff see `ContMDiffMap.cutoffExtendAddHom`.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : ι → E →L[ℝ] ℝ) (U : TopologicalSpace.Opens E)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯

/-- A cutoff supported in the domain and equal to one along the common kernel. -/
structure Cutoff where
  /-- Ambient smooth function. -/
  val : A
  /-- The support is contained in the domain of extension. -/
  tsupport_subset : tsupport (⇑val) ⊆ U
  /-- The cutoff equals one on the common kernel of the equations. -/
  eq_one : ∀ x, (∀ i, L i x = 0) → val x = 1

variable [HasContDiffBump E]

/-- Cover the common kernel by bumps supported in the domain and its complement
by bumps vanishing on the kernel. The resulting cutoff works in any dimension. -/
theorem nonempty_cutoff [LindelofSpace E] (hU : ∀ x, (∀ i, L i x = 0) → x ∈ U) :
    Nonempty (Cutoff L U) := by
  let K : Set E := {x | ∀ i, L i x = 0}
  have hc : IsClosed K := by
    unfold K
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (L i).continuous continuous_const
  have hloc (x : E) : ∃ σ w : A, (∀ᶠ y in 𝓝 x, σ y = 1) ∧
      tsupport (⇑w) ⊆ U ∧ ∀ y ∈ K, w y = σ y := by
    by_cases hx : x ∈ K
    · obtain ⟨σ, hσ, ht⟩ :=
        ContMDiffMap.exists_eq_one_near_tsupport_subset (U.isOpen.mem_nhds (hU x hx))
      exact ⟨σ, σ, hσ, ht, fun _ _ ↦ rfl⟩
    · obtain ⟨σ, hσ, ht⟩ :=
        ContMDiffMap.exists_eq_one_near_tsupport_subset (hc.isOpen_compl.mem_nhds hx)
      refine ⟨σ, 0, hσ, by simp, fun y hy ↦ ?_⟩
      rw [ContMDiffMap.coe_zero, Pi.zero_apply]
      exact (image_eq_zero_of_notMem_tsupport (f := ⇑σ) fun h ↦ ht h hy).symm
  obtain ⟨ρ, ht, he⟩ := ContMDiffMap.exists_tsupport_subset_eq_one_of_locally hloc
  exact ⟨⟨ρ, ht, he⟩⟩

end TauCeti.koszulComplex.Smooth
