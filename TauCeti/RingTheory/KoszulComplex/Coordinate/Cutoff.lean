/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Restriction

/-!
# Cutoff extension for a neighbourhood of a linear subspace

A smooth cutoff supported inside the domain and equal to one on the common
kernel gives an additive extension map. It commutes with multiplication by
restrictions of ambient functions, in particular by the equations.
The extension uses `ContMDiffMap.cutoffExtend` and the choice of cutoff uses
`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`.
-/

public section

noncomputable section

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

/-- Finite-dimensional neighbourhoods of the full zero set admit cutoffs. -/
theorem nonempty_cutoff [FiniteDimensional ℝ E] (hU : ∀ x, (∀ i, L i x = 0) → x ∈ U) :
    Nonempty (Cutoff L U) := by
  have hc : IsClosed {x | ∀ i, L i x = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (L i).continuous continuous_const
  obtain ⟨ρ, hs, _, ht, he⟩ :=
    hc.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓘(ℝ, E)) U.isOpen (fun x hx ↦ hU x hx)
  exact ⟨⟨⟨ρ, hs⟩, ht, fun x hx ↦ (he x).mp hx⟩⟩

end TauCeti.koszulComplex.Smooth
