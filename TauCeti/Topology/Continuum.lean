/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen

/-!
# Nested intersections of continua and irreducible subcontinua

A **continuum** is a nonempty compact connected set. This file proves the standard structural
theorem about them: the intersection of a family of compact connected sets that is *downward
directed* — any two members contain a third — is again compact and connected. Mathlib has the union
counterpart, `IsPreconnected.sUnion_directed`, and Cantor's intersection theorem
`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`, but not the preservation of
connectedness under a directed intersection; this file supplies it.

By Zorn's lemma, a compact, closed, preconnected set `l` in an R₁ space then contains, for every
`s ⊆ l`, a minimal closed preconnected set containing `s`. For a set `s` of two points this is a
continuum *irreducible* between them, as an arc is between its endpoints: see
`TauCeti.IsArcBetween.minimal_isPreconnected`.

Boundary cluster sets, ω-limit sets and prime-end impressions are such intersections under
suitable hypotheses — a continuous map or curve with values in a compact set, approached through
connected regions or along a half-line, or a null chain in a bounded domain — and are then
preconnected or continua: see `TauCeti.isConnected_clusterSetOn`,
`TauCeti.isPreconnected_setOf_mapClusterPt_atTop` and
`TauCeti.IsNullChain.isConnected_nullChainImpression`. Without such hypotheses these sets need not
be connected, or even nonempty.

Both hypotheses on the family are essential. Without directedness a circle and a secant line are
two continua meeting in two points, a disconnected intersection. Without compactness the theorem
fails even for a *decreasing sequence*: in `ℝ × ℝ` the closed connected sets
`(ℝ ×ˢ {0}) ∪ (ℝ ×ˢ {1}) ∪ (Ici n ×ˢ Icc 0 1)` — two parallel lines bridged by a strip that
recedes to infinity — intersect in the two lines, which are disconnected.

The hypotheses of the theorem on minimal sets cannot be dropped either.
* A T₁ space is not enough. Let `l` be the interval `[0, 1]` with the point `1` doubled, which is a
  compact connected T₁ space, and let `s` consist of the two copies of `1`. The closed connected
  sets containing `s` are the sets `s ∪ [r, 1)` with `0 ≤ r < 1`, and none is minimal.
* Compactness of `l` is needed. Let `l = X` be the subspace of the plane formed by the two points
  `(0, 1)` and `(0, -1)` and the graph of `sin (1 / x)` over `(0, 1]`, and let `s` consist of these
  two points. The closed connected sets containing `s` are the unions of `s` and the graph over
  `(0, r]` with `0 < r ≤ 1`, and again none is minimal.
* In a Hausdorff space `l` is closed because it is compact. In an R₁ space this has to be assumed:
  if `s = l` consists of one point of an indiscrete space with two points, no closed set that
  contains `s` is contained in `l`.

## The argument

The intersection `C` is closed and compact, so it suffices to show that whenever `C` is covered
by two disjoint closed sets `u` and `v`, it lies in one of them. The pieces `C ∩ u` and
`C ∩ v` are disjoint closed compact sets, so in an R₁ space, in particular in a Hausdorff space,
they have disjoint open neighbourhoods `U` and `V`, and `C ⊆ U ∪ V`. So `U ∪ V` is a neighbourhood
of `C`, and `exists_subset_nhds_of_isCompact'` — any neighbourhood of the intersection of a directed
family of closed compacts already contains one member — supplies a single `t i ⊆ U ∪ V`. Being
preconnected, `t i` lies in `U` or in `V`, and so does `C`; then `C` misses `v` or `u`
respectively.

## Main results

* `TauCeti.isPreconnected_iInter_of_directed_of_isClosed` — in an R₁ space, the intersection of a
  nonempty directed family of closed compact preconnected sets is preconnected.
* `TauCeti.isPreconnected_iInter_of_directed` — in a Hausdorff space, the intersection of a nonempty
  directed family of compact preconnected sets is preconnected.
* `TauCeti.isConnected_iInter_of_directed` — the continuum form: in a Hausdorff space, the
  intersection of a nonempty directed family of continua is a continuum.
* `IsCompact.exists_minimal_isClosed_isPreconnected` — in an R₁ space, a compact, closed,
  preconnected set containing `s` contains a minimal closed preconnected set containing `s`.

## References

* E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster Sets*, Ch. 1.
* K. Kuratowski, *Topology II*, §47.
* J. G. Hocking and G. S. Young, *Topology*, Theorem 2-11.
* S. Willard, *General Topology*, Theorem 28.4.
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {t : ι → Set X}

/-- **A directed intersection of closed compact preconnected sets is preconnected**, in an R₁ space.
The family `t` is indexed by a nonempty type and directed downwards: any two members contain a
third. In a Hausdorff space the members are closed because they are compact, see
`TauCeti.isPreconnected_iInter_of_directed`. -/
theorem isPreconnected_iInter_of_directed_of_isClosed [R1Space X] [Nonempty ι]
    (htd : Directed (· ⊇ ·) t) (htc : ∀ i, IsCompact (t i)) (htcl : ∀ i, IsClosed (t i))
    (htp : ∀ i, IsPreconnected (t i)) : IsPreconnected (⋂ i, t i) := by
  have hCcl : IsClosed (⋂ i, t i) := isClosed_iInter htcl
  have hCco : IsCompact (⋂ i, t i) :=
    (htc (Classical.arbitrary ι)).of_isClosed_subset hCcl (iInter_subset _ _)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hCcl]
  intro u v hu hv hCuv huv
  -- Separate the two compact halves `C ∩ u` and `C ∩ v` by disjoint open sets `U` and `V`.
  obtain ⟨U, V, hU, hV, hCU, hCV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed (hCco.inter_right hu) (hCco.inter_right hv)
      (hCcl.inter hv) (huv.mono inter_subset_right inter_subset_right)
  have hCUV : (⋂ i, t i) ⊆ U ∪ V := fun x hx =>
    (hCuv hx).imp (fun hxu => hCU ⟨hx, hxu⟩) fun hxv => hCV ⟨hx, hxv⟩
  -- One member `t i` is already covered by `U ∪ V`; being preconnected, it lies in `U` or in `V`,
  -- and then so does the intersection, which therefore misses `v` or `u` respectively.
  obtain ⟨i, hi⟩ :=
    exists_subset_nhds_of_isCompact' htd htc htcl ((hU.union hV).mem_nhdsSet.mpr hCUV)
  rcases (htp i).subset_or_subset hU hV hUV hi with h | h
  · exact .inl fun x hx => (hCuv hx).resolve_right fun hxv =>
      disjoint_left.mp hUV (h (iInter_subset t i hx)) (hCV ⟨hx, hxv⟩)
  · exact .inr fun x hx => (hCuv hx).resolve_left fun hxu =>
      disjoint_left.mp hUV (hCU ⟨hx, hxu⟩) (h (iInter_subset t i hx))

/-- **A directed intersection of compact preconnected sets is preconnected**, in a Hausdorff space.
The family `t` is indexed by a nonempty type and directed downwards: any two members contain a
third.

Both hypotheses on the family are needed; see the module docstring for the two counterexamples. -/
theorem isPreconnected_iInter_of_directed [T2Space X] [Nonempty ι] (htd : Directed (· ⊇ ·) t)
    (htc : ∀ i, IsCompact (t i)) (htp : ∀ i, IsPreconnected (t i)) :
    IsPreconnected (⋂ i, t i) :=
  isPreconnected_iInter_of_directed_of_isClosed htd htc (fun i => (htc i).isClosed) htp

/-- **A directed intersection of continua is a continuum.** The family `t` of nonempty compact
preconnected sets is indexed by a nonempty type and directed downwards. -/
theorem isConnected_iInter_of_directed [T2Space X] [Nonempty ι] (htd : Directed (· ⊇ ·) t)
    (htn : ∀ i, (t i).Nonempty) (htc : ∀ i, IsCompact (t i)) (htp : ∀ i, IsPreconnected (t i)) :
    IsConnected (⋂ i, t i) :=
  ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc
      fun i => (htc i).isClosed,
    isPreconnected_iInter_of_directed htd htc htp⟩

/-- **Irreducible subcontinua.** In an R₁ space, for instance a Hausdorff space, let `l` be a
compact, closed, preconnected set that contains `s`. Among the closed preconnected sets that contain
`s` there is a minimal one contained in `l`.

It is minimal among all closed preconnected sets that contain `s`, not only among those contained in
`l`. It need not be unique: see `TauCeti.IsJordanCurve.exists_ne_minimal_isClosed_isPreconnected`.
If `s` is itself closed and preconnected, for instance empty, it is `s`, by `minimal_iff_eq`. -/
theorem _root_.IsCompact.exists_minimal_isClosed_isPreconnected [R1Space X] {s l : Set X}
    (hlc : IsCompact l) (hl : IsClosed l) (hlp : IsPreconnected l) (hsl : s ⊆ l) :
    ∃ k ⊆ l, Minimal (fun k : Set X ↦ IsClosed k ∧ IsPreconnected k ∧ s ⊆ k) k := by
  -- Zorn's lemma is applied to the sets contained in `l`, which are compact.
  let S : Set (Set X) := {k | (IsClosed k ∧ IsPreconnected k ∧ s ⊆ k) ∧ k ⊆ l}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ m ∈ S, ∀ k ∈ c, m ⊆ k := by
    intro c hcS hc ⟨m, hm⟩
    have : Nonempty c := ⟨m, hm⟩
    have hcl : ∀ k ∈ c, IsClosed k := fun k hk ↦ (hcS hk).1.1
    have hpre : IsPreconnected (⋂₀ c) := by
      rw [sInter_eq_iInter]
      exact isPreconnected_iInter_of_directed_of_isClosed (IsChain.directed (f := id) hc.symm)
        (fun ⟨k, hk⟩ ↦ hlc.of_isClosed_subset (hcl k hk) (hcS hk).2) (fun ⟨k, hk⟩ ↦ hcl k hk)
        fun ⟨_, hk⟩ ↦ (hcS hk).1.2.1
    exact ⟨⋂₀ c, ⟨⟨isClosed_sInter hcl, hpre, subset_sInter fun _ hk ↦ (hcS hk).1.2.2⟩,
      (sInter_subset_of_mem hm).trans (hcS hm).2⟩, fun _ ↦ sInter_subset_of_mem⟩
  obtain ⟨k, hkl, hk⟩ := zorn_superset_nonempty S hS l ⟨⟨hl, hlp, hsl⟩, Subset.rfl⟩
  exact ⟨k, hkl, hk.prop.1, fun m hm hmk ↦ hk.le_of_le ⟨hm, hmk.trans hkl⟩ hmk⟩

end TauCeti
