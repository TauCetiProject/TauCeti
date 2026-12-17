/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Acyclic.Forest
public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible

/-!
# Orientations of a forest and reflections at sinks

Reflecting a quiver at a sink reverses the arrows incident to the sink and preserves the
underlying multigraph (`Quiver.nonempty_reflectList_sum_hom_equiv`). When the underlying
simple graph is a finite forest, `Quiver.exists_isSinkAdmissible_reflectList_equiv` gives a
converse for orientations without loops or opposing arrows. All parallel arrows along one
edge must point the same way, but their number may be arbitrary.

To reverse the arrows from `u` to `w`, delete their common edge from the forest. The component
of `w` has no outgoing arrows and admits a sink ordering. Reflecting along this ordering
reverses precisely the arrows over the deleted edge. We repeat this operation on edges
where the two orientations disagree.

## References

* I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and Gabriel's theorem*,
  Russian Math. Surveys **28** (1973), 17--32.
* H. Derksen, J. Weyman, *An Introduction to Quiver Representations*, Chapter 4.
-/

public section

universe u v v'

variable {V : Type u} [Finite V]

namespace TauCeti.Quiver

/-- A sink ordering of the component on the target side of a bridge separates the endpoints
of that bridge and keeps the endpoints of every other arrow together. -/
private theorem IsAcyclic.exists_isSinkAdmissible_cut [q : Quiver.{v} V] (hacyc : IsAcyclic V)
    {u w : V} (e : u ⟶ w) (hbridge : (underlyingGraph V).IsBridge s(u, w)) :
    ∃ l : List V, IsSinkAdmissible q l ∧ l.Nodup ∧ w ∈ l ∧ u ∉ l ∧
      ∀ a b : V, s(a, b) ≠ s(u, w) → (a ⟶ b) → (a ∈ l ↔ b ∈ l) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let H := (underlyingGraph V).deleteEdges {s(u, w)}
  obtain ⟨l, hnd, hmem, hp⟩ :=
    hacyc.exists_pairwise_isEmpty_hom (Finset.univ.filter fun x ↦ H.Reachable w x)
  have mem (x : V) : x ∈ l ↔ H.Reachable w x := by simp [hmem]
  have hu : u ∉ l := fun h ↦ (SimpleGraph.isBridge_iff.mp hbridge) ((mem u).mp h).symm
  have hsame (a b : V) (hne : s(a, b) ≠ s(u, w)) (f : a ⟶ b) : a ∈ l ↔ b ∈ l := by
    have hab : a ≠ b := fun h ↦ (hacyc.isEmpty_hom_self a).elim (h ▸ f)
    have hadj : H.Adj a b :=
      SimpleGraph.deleteEdges_adj.mpr ⟨underlyingGraph_adj_of_hom f hab, by simpa using hne⟩
    rw [mem, mem]
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  refine ⟨l, isSinkAdmissible_of_pairwise q hnd (fun x _ ↦ hacyc.isEmpty_hom_self x) hp ?_,
    hnd, (mem w).mpr .rfl, hu, hsame⟩
  -- Only the bridge crosses the cut, and its arrows point into the component.
  refine fun a ha b hb ↦ ⟨fun f ↦ ?_⟩
  by_cases h : s(a, b) = s(u, w)
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu ha
    · exact (hacyc.isEmpty_hom_of_path e.toPath).elim f
  · exact hb ((hsame a b h f).mp ha)

end TauCeti.Quiver

namespace Quiver

open TauCeti.Quiver

variable (q : Quiver.{v} V) (q' : Quiver.{v'} V)
  (hrev : ∀ a b : V, q.Hom a b → IsEmpty (q.Hom b a))
  (hrev' : ∀ a b : V, q'.Hom a b → IsEmpty (q'.Hom b a))
  (hG : (@underlyingGraph V q).IsAcyclic)
include hrev hrev' hG

/-- Reverse the edges on which the two orientations disagree. This step only compares
directions, so the two quivers need not even have the same underlying graph. -/
private theorem exists_isSinkAdmissible_no_reverse :
    ∃ l : List V, IsSinkAdmissible q l ∧
      ∀ a b : V, (reflectList q l).Hom a b → IsEmpty (q'.Hom b a) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  -- Induct on a finite set containing every ordered pair that still needs reversal.
  obtain ⟨s, hs⟩ : ∃ s : Finset (V × V), ∀ a b : V, q.Hom a b → q'.Hom b a → (a, b) ∈ s :=
    ⟨Finset.univ, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  induction s using Finset.eraseInduction generalizing q with | _ s ih =>
  by_cases h : ∀ a b : V, q.Hom a b → IsEmpty (q'.Hom b a)
  · exact ⟨[], isSinkAdmissible_nil q, by rwa [reflectList_nil]⟩
  push Not at h
  obtain ⟨u, w, e, ⟨f⟩⟩ := h
  have hacyc := @isAcyclic_of_isAcyclic_underlyingGraph V q hrev hG
  have huw : u ≠ w := fun h ↦ (hacyc.isEmpty_hom_self u).elim (h ▸ e)
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG
    (@underlyingGraph_adj_of_hom V q u w e huw)
  obtain ⟨l, hl, hnd, hw, hu, hsame⟩ := hacyc.exists_isSinkAdmissible_cut e hbridge
  have hcut : ¬(u ∈ l ↔ w ∈ l) := fun h ↦ hu (h.mpr hw)
  let r := reflectList q l
  have hr (a b : V) : r.Hom a b → IsEmpty (r.Hom b a) := by
    by_cases hab : a ∈ l ↔ b ∈ l
    · rw [hom_reflectList q hnd hab, hom_reflectList q hnd hab.symm]
      exact hrev a b
    · have hba : ¬(b ∈ l ↔ a ∈ l) := fun h ↦ hab h.symm
      rw [hom_reflectList_of_not_iff q hnd hab, hom_reflectList_of_not_iff q hnd hba]
      exact hrev b a
  have hG' : (@underlyingGraph V r).IsAcyclic := by
    rwa [underlyingGraph_congr fun a b _ ↦
      (q.nonempty_reflectList_sum_hom_equiv l a b).some.nonempty_congr]
  have hs' (a b : V) (x : r.Hom a b) (y : q'.Hom b a) : (a, b) ∈ s.erase (u, w) := by
    by_cases hab : s(a, b) = s(u, w)
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hom_reflectList_of_not_iff q hnd hcut] at x
        exact (hrev a b e).elim x
      · exact (hrev' a b f).elim y
    refine Finset.mem_erase.mpr ⟨?_, hs a b ?_ y⟩
    · intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hab rfl
    by_cases hmem : a ∈ l ↔ b ∈ l
    · rwa [hom_reflectList q hnd hmem] at x
    · rw [hom_reflectList_of_not_iff q hnd hmem] at x
      have hba : s(b, a) ≠ s(u, w) := fun he ↦ hab (Sym2.eq_swap.trans he)
      exact (hmem (hsame b a hba x).symm).elim
  obtain ⟨l', hl', he⟩ := ih (u, w) (hs u w e f) r hr hG' hs'
  exact ⟨l ++ l', isSinkAdmissible_append.mpr ⟨hl, hl'⟩, by rwa [reflectList_append]⟩

/-- Two orientations of the same multigraph on a finite vertex type are related by reflections
at sinks if their underlying simple graph is a forest. In each orientation no arrow has a
reverse, so parallel arrows are allowed and loops are excluded. -/
theorem exists_isSinkAdmissible_reflectList_equiv
    (h : ∀ a b : V, Nonempty ((q.Hom a b ⊕ q.Hom b a) ≃ (q'.Hom a b ⊕ q'.Hom b a))) :
    ∃ l : List V, IsSinkAdmissible q l ∧
      ∀ a b : V, Nonempty ((reflectList q l).Hom a b ≃ q'.Hom a b) := by
  obtain ⟨l, hl, hdir⟩ := q.exists_isSinkAdmissible_no_reverse q' hrev hrev' hG
  refine ⟨l, hl, fun a b ↦ ?_⟩
  obtain ⟨e⟩ := q.nonempty_reflectList_sum_hom_equiv l a b
  let E := e.trans (h a b).some
  rcases isEmpty_or_nonempty (q'.Hom a b) with hempty | hne
  · have : IsEmpty ((reflectList q l).Hom a b) := ⟨fun x ↦ by
      rcases E (.inl x) with y | y
      · exact hempty.false y
      · exact (hdir a b x).false y⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  · obtain ⟨y⟩ := hne
    have : IsEmpty (q'.Hom b a) := hrev' a b y
    have : IsEmpty ((reflectList q l).Hom b a) := ⟨fun x ↦ (hdir b a x).false y⟩
    exact ⟨((Equiv.sumEmpty _ _).symm.trans E).trans (Equiv.sumEmpty _ _)⟩

end Quiver
