/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Section.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.NowhereZero
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Nowhere-zero sections of bundles of rank above the dimension of the base

Let `E → B` be a continuous real vector bundle over a compact Hausdorff space `B` which is locally
homeomorphic to a normed space `X`, such as a compact topological manifold. If the rank of `E` is
larger than the dimension of `X`, then `E` has a continuous section without zeros
(`TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`). Neither the bundle nor the
base is assumed to be smooth.

Locally this is an approximation statement: a continuous map from a closed subset of `X` to a
normed space `F` of larger dimension is uniformly close to the restriction of a continuous map
`X → F` without zeros (`ContinuousOn.exists_continuous_forall_ne_zero_dist_lt`), because the range
of a differentiable map `X → F` has dense complement. Over a compact base finitely many such
corrections, each too small to create a zero where the section is already nonzero, remove all the
zeros of the zero section.

## Main results

* `TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`: a bundle of rank larger than
  the dimension of its compact base has a continuous section without zeros.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 3 and 4.
-/

public section

open Bundle Module Set Topology
open scoped Manifold

namespace TauCeti

variable {X B F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace B] [ChartedSpace X B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

omit [ChartedSpace X B] [T2Space B] [CompactSpace B] in
/-- The approximation of a map to `F` by maps without zeros, on a compact subset of the source of a
chart. -/
private theorem exists_continuousOn_forall_ne_zero_dist_lt [FiniteDimensional ℝ X]
    (hdim : finrank ℝ X < finrank ℝ F) (φ : OpenPartialHomeomorph B X)
    {T : Set B} (hT : IsCompact T) (hTφ : T ⊆ φ.source) {g : B → F} (hg : ContinuousOn g T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : B → F, ContinuousOn h φ.source ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ T, dist (h x) (g x) < δ := by
  have hφ : MapsTo φ.symm (φ '' T) T := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [φ.left_inv (hTφ hx)]
  obtain ⟨h, hh, hh₀, hhg⟩ := ContinuousOn.exists_continuous_forall_ne_zero_dist_lt hdim
    (hT.image_of_continuousOn (φ.continuousOn.mono hTφ)).isClosed
    (hg.comp (φ.continuousOn_symm.mono (φ.mapsTo.mono_left hTφ).image_subset) hφ) hδ
  exact ⟨h ∘ φ, hh.comp_continuousOn φ.continuousOn, fun x ↦ hh₀ (φ x), fun x hx ↦ by
    simpa [φ.left_inv (hTφ hx)] using hhg _ (mem_image_of_mem φ hx)⟩

/-- Every point has a closed neighbourhood `N` such that a continuous section without zeros on a
closed set `K` can be replaced by one without zeros on `K ∪ N`. -/
private theorem exists_nhds_forall_exists_section_ne_zero [FiniteDimensional ℝ X]
    (hdim : finrank ℝ X < finrank ℝ F) (x₀ : B) :
    ∃ N ∈ 𝓝 x₀, IsClosed N ∧ ∀ (K : Set B) (_ : IsClosed K) (σ : ∀ x, E x)
      (_ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (_ : ∀ x ∈ K, σ x ≠ 0),
      ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
        ∀ x ∈ K ∪ N, σ' x ≠ 0 := by
  let e := trivializationAt F E x₀
  let φ := chartAt X x₀
  let U := φ.source ∩ e.baseSet
  have hU : IsOpen U := φ.open_source.inter e.open_baseSet
  have hx₀ : U ∈ 𝓝 x₀ := hU.mem_nhds ⟨mem_chart_source X x₀, mem_baseSet_trivializationAt F E x₀⟩
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset hx₀
  refine ⟨N, hN, hNc, fun K hK σ hσ hσK ↦ ?_⟩
  obtain ⟨χ, hχU, hχN, hχI⟩ := exists_tsupport_one_of_isOpen_isClosed hU
    isClosed_closure.isCompact hNc hNU
  have hT : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  -- The section read in the trivialization, and a lower bound of its norm where it is nonzero.
  let g : B → F := fun x ↦ (e ⟨x, σ x⟩).2
  have hg : ContinuousOn g U :=
    (e.continuousOn_section_iff (s := σ) inter_subset_right).1 hσ.continuousOn
  have hge (x : B) (hx : x ∈ e.baseSet) : e.continuousLinearMapAt ℝ x (σ x) = g x :=
    e.continuousLinearMapAt_apply_of_mem ℝ hx _
  have hg₀ : ∀ x ∈ K ∩ tsupport χ, 0 < ‖g x‖ := fun x hx ↦ norm_pos_iff.2 fun h ↦ hσK x hx.1 <| by
    have hxe := (hχU hx.2).2
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) hxe (σ x), hge x hxe, h, map_zero]
  obtain ⟨δ, hδ, hδg⟩ := (hT.inter_left hK).exists_forall_le' (f := fun x ↦ ‖g x‖)
    (hg.mono (inter_subset_right.trans hχU)).norm hg₀
  -- Add the difference to a nowhere-zero approximation `h`, cut off by `χ`.
  obtain ⟨h, hh, hh₀, hhg⟩ := exists_continuousOn_forall_ne_zero_dist_lt hdim φ hT
    (hχU.trans inter_subset_left) (hg.mono hχU) hδ
  let τ : ∀ x, E x := fun x ↦ e.symmL ℝ x (h x - g x)
  have hτ : ContinuousOn (fun x ↦ (⟨x, τ x⟩ : TotalSpace F E)) U :=
    (e.continuousOn_section_iff (s := τ) inter_subset_right).2
      (((hh.mono inter_subset_left).sub hg).congr fun x hx ↦
        (e.continuousLinearMapAt_apply_of_mem ℝ hx.2 _).symm.trans
          (e.continuousLinearMapAt_symmL hx.2 _))
  refine ⟨fun x ↦ σ x + χ x • τ x, hσ.add_section ℝ
    (ContinuousOn.smul_section_of_tsupport χ.continuous hU hχU hτ), fun x hx ↦ ?_⟩
  by_cases hxT : x ∈ tsupport χ
  · -- In the trivialization the new section is `g + χ • (h - g)`, which is `h` on `N`.
    have hxe := (hχU hxT).2
    refine fun h₀ ↦ (?_ : g x + χ x • (h x - g x) ≠ 0) ?_
    · rcases hx with hxK | hxN
      · have hlt : ‖h x - (1 : ℝ) • g x‖ < 1 * ‖g x‖ := by
          simpa [dist_eq_norm] using (hhg x hxT).trans_le (hδg x ⟨hxK, hxT⟩)
        refine fun h₁ ↦ zero_notMem_segment_of_norm_sub_smul_lt hlt ?_
        rw [segment_symm, segment_eq_image']
        exact ⟨χ x, hχI x, h₁⟩
      · simpa [hχN hxN] using hh₀ x
    · rw [← map_zero (e.continuousLinearMapAt ℝ x), ← h₀, map_add, map_smul, hge x hxe,
        e.continuousLinearMapAt_symmL hxe]
  · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxT
    have hxK : x ∈ K := hx.resolve_right fun hxN ↦ by simpa [hχx] using hχN hxN
    simpa [hχx] using hσK x hxK

variable (X) in
/-- **A bundle of rank larger than the dimension of its base has a section without zeros.** Let `E`
be a continuous real vector bundle over a compact Hausdorff space `B` locally homeomorphic to the
normed space `X`. If the fibre `F` of `E` has larger dimension than `X`, then `E` has a continuous
section without zeros. -/
theorem exists_continuous_section_forall_ne_zero_of_finrank_lt
    (hdim : finrank ℝ X < finrank ℝ F) :
    ∃ σ : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0 := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b⟩⟩
  · exact ⟨0, Trivialization.continuous_zeroSection ℝ, fun x ↦ isEmptyElim x⟩
  have : Nonempty B := ⟨b⟩
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold B 𝓘(ℝ, X)
  choose N hN hNc hstep using exists_nhds_forall_exists_section_ne_zero (E := E) hdim
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover N hN
  -- Correct the zero section successively over the closed sets of the finite cover.
  have key (t : Finset B) : ∃ σ : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧
      ∀ x ∈ ⋃ y ∈ t, N y, σ x ≠ 0 := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨0, Trivialization.continuous_zeroSection ℝ, by simp⟩
    | insert a t _ ih =>
      obtain ⟨σ, hσ, hσt⟩ := ih
      obtain ⟨σ', hσ', hσ't⟩ :=
        hstep a _ (t.finite_toSet.isClosed_biUnion fun y _ ↦ hNc y) σ hσ hσt
      exact ⟨σ', hσ', by simpa [union_comm] using hσ't⟩
  obtain ⟨σ, hσ, hσt⟩ := key t
  exact ⟨σ, hσ, fun x ↦ hσt x (ht ▸ mem_univ x)⟩

end TauCeti
