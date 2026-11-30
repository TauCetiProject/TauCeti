/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Equicontinuous families at a point

Equicontinuity at a point is insensitive to finitely many members of a family, provided each of
them is continuous there (`equicontinuousAt_finite`). For a sequence `F : ℕ → X → α` this means
that equicontinuity at `x₀` of a tail `n ↦ F (n + N)` and continuity at `x₀` of the first `N`
members give equicontinuity at `x₀` of the whole sequence
(`TauCeti.equicontinuousAt_of_equicontinuousAt_add`). Local arguments often control a sequence
only from some index on, with the index depending on the point; this lemma assembles such local
control into equicontinuity of the original sequence.

Equicontinuity within a neighbourhood of `x₀` is equicontinuity at `x₀`
(`EquicontinuousWithinAt.equicontinuousAt`), as for continuity.

If a family is equicontinuous on a set of indices belonging to a filter and its centre values
lie eventually in a compact set, finitely many members of an open target cover suffice on
one compact source neighbourhood. The selected target window depends only on the centre
value. The neighbourhood may also be taken inside each corresponding source window
(`TauCeti.exists_finite_target_windows_of_eventually_equicontinuousAt`).
-/

public section

open Filter Set Topology

variable {ι X α : Type*} [TopologicalSpace X] [UniformSpace α]

/-- A family equicontinuous at `x₀` within a neighbourhood of `x₀` is equicontinuous at `x₀`. -/
theorem EquicontinuousWithinAt.equicontinuousAt {F : ι → X → α} {S : Set X} {x₀ : X}
    (hF : EquicontinuousWithinAt F S x₀) (hS : S ∈ 𝓝 x₀) : EquicontinuousAt F x₀ := by
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.2 hS] at hF

namespace TauCeti

/-- A sequence of functions is equicontinuous at `x₀` if one of its tails `n ↦ F (n + N)` is,
and its first `N` members are continuous at `x₀`. -/
theorem equicontinuousAt_of_equicontinuousAt_add {F : ℕ → X → α} {x₀ : X} (N : ℕ)
    (hF : EquicontinuousAt (fun n ↦ F (n + N)) x₀) (hc : ∀ n < N, ContinuousAt (F n) x₀) :
    EquicontinuousAt F x₀ := by
  intro U hU
  have hfin : EquicontinuousAt (fun n : Fin N ↦ F n) x₀ :=
    equicontinuousAt_finite.2 fun n ↦ hc n n.isLt
  filter_upwards [hF U hU, hfin U hU] with x htail hhead n
  rcases lt_or_ge n N with hn | hn
  · exact hhead ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact htail k

/-- Suppose that a family is equicontinuous at `x₀` on a set of indices belonging to a filter,
and that its values at `x₀` eventually lie in a compact set `K`. From open target windows
covering `K`, choose finitely many and a single compact source neighbourhood `P`. For every
eventual index the window selected by the centre value contains the image of all of `P`.
The neighbourhood lies in the prescribed `Q` and in every selected source window `V i`. -/
theorem exists_finite_target_windows_of_eventually_equicontinuousAt
    {κ : Type*} [LocallyCompactSpace X] {l : Filter κ} {F : κ → X → α} {x₀ : X}
    (hF : ∃ s ∈ l, EquicontinuousAt (fun k : s ↦ F k) x₀)
    {Q : Set X} (hQ : Q ∈ 𝓝 x₀) {K : Set α} (hK : IsCompact K)
    (hcentre : ∀ᶠ k in l, F k x₀ ∈ K)
    (V : ι → Set X) (hV : ∀ i, V i ∈ 𝓝 x₀)
    (W : ι → Set α) (hW : ∀ i, IsOpen (W i)) (hcover : K ⊆ ⋃ i, W i) :
    ∃ (t : Finset ι) (P : Set X) (select : K → t),
      IsCompact P ∧ P ∈ 𝓝 x₀ ∧ P ⊆ Q ∧ (∀ i ∈ t, P ⊆ V i) ∧
        ∀ᶠ k in l, ∃ hk : F k x₀ ∈ K, MapsTo (F k) P (W (select ⟨F k x₀, hk⟩)) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hW hcover
  have hfinite : K ⊆ ⋃ i : t, W i := by
    intro y hy
    obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨i, hit⟩, hi⟩
  obtain ⟨U, hU, hLeb⟩ := lebesgue_number_lemma hK (fun i : t ↦ hW i) hfinite
  choose select hselect using fun y : K ↦ hLeb y y.property
  obtain ⟨s, hs, hEq⟩ := hF
  have hNear := hEq (Prod.swap ⁻¹' U) (symm_le_uniformity hU)
  have hSource : Q ∩ (⋂ i ∈ t, V i) ∈ 𝓝 x₀ :=
    inter_mem hQ ((biInter_finset_mem _).2 fun i _ ↦ hV i)
  obtain ⟨P, ⟨hPx, hP⟩, hSub⟩ := (compact_basis_nhds x₀).mem_iff.1 (inter_mem hSource hNear)
  refine ⟨t, P, select, hP, hPx, fun _ hz ↦ (hSub hz).1.1, ?_, ?_⟩
  · exact fun i hi _ hz ↦ mem_iInter₂.1 (hSub hz).1.2 i hi
  · filter_upwards [hcentre, hs] with k hk hks
    exact ⟨hk, fun _ hz ↦ hselect ⟨F k x₀, hk⟩ ((hSub hz).2 ⟨k, hks⟩)⟩

end TauCeti
