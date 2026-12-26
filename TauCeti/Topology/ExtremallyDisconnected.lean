/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ExtremallyDisconnected
import TauCeti.Topology.ClusterSet

/-!
# Open subsets of extremally disconnected spaces

In an extremally disconnected space, the closure of an open subset behaves like the Stone–Čech
compactification of this subset: continuous maps to a compact Hausdorff space extend to it.
Compact Hausdorff extremally disconnected spaces are projective; this file has the form of this
result for continuous sections.

## Main statements

* `ExtremallyDisconnected.closure_inter_closure`: the closures of two open subsets of an extremally
  disconnected space meet in the closure of their intersection.
* `ExtremallyDisconnected.exists_continuousMap_eqOn`: a map from an extremally disconnected space to
  a compact Hausdorff space that is continuous on an open subset `U` agrees on `U` with a continuous
  map on the whole space.
* `ExtremallyDisconnected.exists_continuous_rightInverse`: a continuous surjection from a compact
  Hausdorff space to an extremally disconnected compact Hausdorff space has a continuous section.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459][fargues-scholze2021], proof of Lemma VII.1.7
* [A. M. Gleason, *Projective topological spaces*][gleason1958], Lemma 2.2 and
  Theorem 2.5
-/

public section

open Set Filter Topology

universe u v

namespace ExtremallyDisconnected

variable {X Y : Type*} [TopologicalSpace X] [ExtremallyDisconnected X] {U V : Set X}

/-- In an extremally disconnected space, the closures of two open subsets meet in the closure of
their intersection. -/
theorem closure_inter_closure (hU : IsOpen U) (hV : IsOpen V) :
    closure U ∩ closure V = closure (U ∩ V) := by
  refine (((open_closure U hU).inter_closure).trans ?_).antisymm
    (closure_inter_subset_inter_closure U V)
  exact closure_minimal (hV.closure_inter) isClosed_closure

/-- A map from an extremally disconnected space to a compact Hausdorff space that is continuous on
an open subset `U` agrees on `U` with a continuous map on the whole space. -/
theorem exists_continuousMap_eqOn [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) : ∃ g : C(X, Y), EqOn g f U := by
  classical
  obtain ⟨F, hF, hFf⟩ := TauCeti.exists_continuousOn_closure_eqOn hf isCompact_univ
    (mapsTo_univ f U) fun x _ y hy z hz ↦ by
      by_contra hyz
      obtain ⟨O, O', hO, hO', hyO, hzO', hd⟩ := t2_separation hyz
      have key {w : Y} {N : Set Y} (hw : w ∈ TauCeti.clusterSetOn f U x) (hN : IsOpen N)
          (hwN : w ∈ N) : x ∈ closure (U ∩ f ⁻¹' N) := by
        rw [TauCeti.mem_clusterSetOn_iff_frequently] at hw
        rw [mem_closure_iff_frequently]
        exact (frequently_nhdsWithin_iff.mp (hw N (hN.mem_nhds hwN))).mono fun _ h ↦ ⟨h.2, h.1⟩
      have hdisj : Disjoint (U ∩ f ⁻¹' O) (U ∩ f ⁻¹' O') :=
        (hd.preimage f).mono inter_subset_right inter_subset_right
      exact (disjoint_closure_of_disjoint_isOpen hdisj (hf.isOpen_inter_preimage hU hO)
        (hf.isOpen_inter_preimage hU hO')).notMem_of_mem_left (key hy hO hyO) (key hz hO' hzO')
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, -⟩
  · rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
    · exact ⟨⟨f, continuous_of_const fun x ↦ isEmptyElim x⟩, eqOn_empty _ _⟩
    · exact ⟨.const X (f x), eqOn_empty _ _⟩
  · have hcl : IsClopen (closure U) := ⟨isClosed_closure, open_closure U hU⟩
    refine ⟨⟨(closure U).piecewise F fun _ ↦ f u, ?_⟩, fun x hx ↦ ?_⟩
    · refine continuous_piecewise (by simp [hcl.frontier_eq]) (by rwa [closure_closure])
        continuousOn_const
    · rw [ContinuousMap.coe_mk, piecewise_eq_of_mem _ _ _ (subset_closure hx), hFf hx]

/-- A continuous surjection from a compact Hausdorff space to an extremally disconnected compact
Hausdorff space has a continuous section. The two spaces can live in different universes, unlike in
`CompactT2.ExtremallyDisconnected.projective`. -/
theorem exists_continuous_rightInverse {S : Type u} {E : Type v} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [ExtremallyDisconnected S] [TopologicalSpace E] [CompactSpace E]
    [T2Space E] {p : E → S} (hp : Continuous p) (hs : p.Surjective) :
    ∃ s : S → E, Continuous s ∧ ∀ x, p (s x) = x := by
  have : ExtremallyDisconnected (ULift.{v} S) := ⟨fun U hU ↦ by
    rw [← Homeomorph.ulift.symm.isOpen_preimage, Homeomorph.preimage_closure]
    exact ExtremallyDisconnected.open_closure _ (hU.preimage Homeomorph.ulift.symm.continuous)⟩
  obtain ⟨h, hh, hph⟩ := CompactT2.ExtremallyDisconnected.projective (A := ULift.{v} S)
    (Y := ULift.{u} E) (Z := ULift.{v} S) continuous_id
    (g := fun e ↦ ULift.up (p e.down)) (by fun_prop)
    (fun x ↦ (hs x.down).elim fun e he ↦ ⟨⟨e⟩, congrArg ULift.up he⟩)
  exact ⟨fun x ↦ (h ⟨x⟩).down, by fun_prop, fun x ↦ congrArg ULift.down (congrFun hph ⟨x⟩)⟩

end ExtremallyDisconnected
