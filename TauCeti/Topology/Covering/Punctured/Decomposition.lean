/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Punctured.Disc
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.Covering.Finite.Basic
import TauCeti.Topology.Covering.Finite.Components
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Decomposition of a finite cover of the punctured unit disc

Each connected component has a power-map parametrization. The exponents are positive
and sum to the number of sheets of the original cover. This simultaneous form of
`IsCoveringMap.exists_homeomorph_connectedComponent_puncturedDiscPow_comp_eq_iff`
keeps the components as indices, so that parametrizations can be used to attach one
point per component even when several branches have the same limiting value.

See Forster, *Lectures on Riemann Surfaces*, §5, Theorem 5.10.
-/

public section

open Metric Set TauCeti

namespace IsCoveringMap

/-- A finite covering of the punctured unit disc has finitely many components. Each admits
a parametrization by the punctured unit disc in which the projection is a power map, and
the sum of these powers' exponents is the cardinality of the fibre over `w`. This includes
the empty cover, with an empty sum. -/
theorem exists_puncturedDiscPow_components {E : Type*} [TopologicalSpace E]
    {p : E → ↥(ball (0 : ℂ) 1 \ {0})} (hp : IsCoveringMap p)
    (w : ↥(ball (0 : ℂ) 1 \ {0})) (hfin : Finite (p ⁻¹' {w})) :
    Finite (ConnectedComponents E) ∧
      ∃ d : ConnectedComponents E → ℕ+, (∑ᶠ i, (d i : ℕ)) = Nat.card (p ⁻¹' {w}) ∧
        ∀ i, ∃ h : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {i} : Set E),
          ∀ z, p (h z) = puncturedDiscPow (d i).ne_zero z := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) one_pos)
  have : LocallyPathConnectedSpace ↥(ball (0 : ℂ) 1 \ {0}) :=
    (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hf := finite_fiber_of_finite_fiber hp hfin
  have := hp.finite_connectedComponents hf
  let s (i : ConnectedComponents E) := (ConnectedComponents.mk ⁻¹' {i} : Set E) ∩ p ⁻¹' {w}
  have hs (i) : (s i).Finite := (Set.toFinite _).subset inter_subset_right
  have hpos (i) : 0 < (s i).ncard := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    have : ConnectedSpace (connectedComponent x) :=
      Subtype.connectedSpace isConnected_connectedComponent
    obtain ⟨y, hy⟩ := (hp.domRestrict_of_isClopen_of_locallyConnectedSpace
      (isClopen_connectedComponent (x := x))).surjective w
    refine (ncard_pos (hs _)).2 ⟨y, ?_, hy⟩
    rw [connectedComponents_preimage_singleton]
    exact y.property
  refine ⟨inferInstance, fun i ↦ ⟨_, hpos i⟩, ?_, ?_⟩
  · have hu : ⋃ i, s i = p ⁻¹' {w} := by ext; simp [s]
    have hd : Pairwise (Function.onFun Disjoint s) := by
      intro i j hij
      exact Set.disjoint_left.2 fun _ hi hj ↦ hij (hi.1.symm.trans hj.1)
    exact (ncard_iUnion_of_finite hs hd).symm.trans (by rw [hu, Nat.card_coe_set_eq])
  · intro i
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    have hc : (s (ConnectedComponents.mk x)).ncard =
        {y ∈ connectedComponent x | p y = w}.ncard := by
      unfold s
      rw [connectedComponents_preimage_singleton]
      simp only [inter_def, mem_preimage, mem_singleton_iff]
    rw [connectedComponents_preimage_singleton]
    obtain ⟨h, hh⟩ := (hp.exists_homeomorph_connectedComponent_puncturedDiscPow_comp_eq_iff
      (fun v ↦ Set.toFinite _) x (hpos _).ne' w).2 hc.symm
    exact ⟨h.symm, fun z ↦ (congrFun hh (h.symm z)).symm.trans
      (congrArg _ (h.apply_symm_apply z))⟩

end IsCoveringMap
