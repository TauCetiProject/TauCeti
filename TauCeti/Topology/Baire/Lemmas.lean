/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.LocallyClosed
import TauCeti.Topology.LocallyClosed

/-!
# Meagre sets and closed covers of open sets

A set `s` in a topological space `X` is meagre (`IsMeagre s`) when its complement belongs to the
`residual` filter. Consequently, meagreness is invariant under eventual equality
`s =ᶠ[residual X] t` (written `s =ᵇ t` when `Mathlib.Topology.Baire.BaireMeasurable` is open).

In a Baire space, a nonempty open set covered by countably many closed sets meets the interior of
one of them. This is the form of the Baire category theorem used in arguments that localize a
property holding at every point of an open set to an open subset where it holds uniformly.

Being a Baire space is a local property: a space in which every point has an open neighbourhood
which is a Baire space is itself one.

By **Banach's category theorem**, in any topological space, an arbitrary union of open sets each
meeting a set `s` in a meagre set itself meets `s` in a meagre set
(`TauCeti.isMeagre_inter_sUnion_of_isOpen`); in particular, an arbitrary union of meagre open sets
is meagre (`TauCeti.isMeagre_sUnion_of_isOpen`).

## Main results

* `IsMeagre.congr`: if `s` is meagre and `s =ᶠ[residual X] t`, then `t` is meagre.
* `TauCeti.isMeagre_congr`: if `s =ᶠ[residual X] t`, then `IsMeagre s ↔ IsMeagre t`.
* `TauCeti.isMeagre_iUnion_iff`: a countable union is meagre exactly when each member is.
* `TauCeti.isMeagre_inter_sUnion_of_isOpen` and `TauCeti.isMeagre_sUnion_of_isOpen`: Banach's
  category theorem in an arbitrary topological space.
* `Homeomorph.isMeagre_preimage`, `Homeomorph.isMeagre_image`: meagreness is invariant under
  homeomorphisms.
* `IsGδ.isMeagre_sdiff`, `IsOpen.subset_closure_of_isMeagre_sdiff`: a set in the closure of a `G_δ`
  set `s` is contained in `s` up to a meagre set; conversely, in a Baire space, an open set
  contained in `s` up to a meagre set lies in the closure of `s`.
* `BaireMeasurableSet.exists_isOpen_nonempty_isMeagre_sdiff`: a non-meagre set with the Baire
  property is comeagre in some nonempty open set.
* `IsOpen.exists_inter_interior_nonempty_of_subset_iUnion`: a countable closed cover of a nonempty
  open set `W` in a Baire space has a member whose interior meets `W`.
* `Set.Nonempty.exists_isOpen_inter_subset_of_subset_iUnion`: a countable cover of a nonempty
  Baire subspace `P` by relatively closed sets has a member that contains a nonempty relatively
  open part of `P`.
* `BaireSpace.of_forall_exists_isOpen`: a space covered by open Baire subspaces is a Baire space.
-/

public section

open Filter Set

/-- Meagreness transfers across eventual equality with respect to `residual X`. -/
theorem IsMeagre.congr {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsMeagre s)
    (h : s =ᶠ[residual X] t) : IsMeagre t := by
  rw [IsMeagre, ← eventually_mem_set] at hs ⊢
  exact hs.mp (h.compl.mem_iff.mono fun _ hiff hx => hiff.1 hx)

/-- A preimage under a homeomorphism is meagre exactly when the set is. -/
@[simp]
theorem Homeomorph.isMeagre_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set Y} : IsMeagre (e ⁻¹' s) ↔ IsMeagre s :=
  ⟨fun h => by simpa only [e.image_preimage] using e.isInducing.isMeagre_image h,
    fun h => by simpa only [e.image_symm] using e.symm.isInducing.isMeagre_image h⟩

/-- An image under a homeomorphism is meagre exactly when the set is. -/
@[simp]
theorem Homeomorph.isMeagre_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} : IsMeagre (e '' s) ↔ IsMeagre s := by
  rw [← e.preimage_symm, e.symm.isMeagre_preimage]

/-- A non-meagre set with the Baire property is comeagre in some nonempty open set: it differs
from an open set `u` by a meagre set, so `u` is not meagre, hence nonempty. -/
theorem BaireMeasurableSet.exists_isOpen_nonempty_isMeagre_sdiff {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : BaireMeasurableSet s) (hn : ¬ IsMeagre s) :
    ∃ u, IsOpen u ∧ u.Nonempty ∧ IsMeagre (u \ s) := by
  obtain ⟨u, hu, hsu⟩ := hs.residualEq_isOpen
  exact ⟨u, hu, nonempty_of_not_isMeagre fun h ↦ hn (h.congr hsu.symm),
    hsu.mono fun _ hx hxus ↦ hxus.2 (hx.2 hxus.1)⟩

/-- A set contained in the closure of a `G_δ` set `s` is contained in `s` up to a meagre set. -/
theorem IsGδ.isMeagre_sdiff {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsGδ s)
    (h : t ⊆ closure s) : IsMeagre (t \ s) := by
  -- Adding the open complement of `closure s` to `s` gives a dense `G_δ` set.
  have hd : Dense (s ∪ (closure s)ᶜ) := by
    rw [← coborder_eq_union_closure_compl]
    exact dense_coborder
  exact mem_of_superset (residual_of_dense_Gδ (hs.union isClosed_closure.isOpen_compl.isGδ) hd)
    fun x hx hxt ↦ hx.elim hxt.2 fun hxc ↦ hxc (h hxt.1)

/-- In a Baire space, an open set contained in `s` up to a meagre set lies in the closure of
`s`. -/
theorem IsOpen.subset_closure_of_isMeagre_sdiff {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U s : Set X} (hU : IsOpen U) (h : IsMeagre (U \ s)) : U ⊆ closure s :=
  ((dense_of_mem_residual h).open_subset_closure_inter hU).trans <|
    closure_mono fun _ hx ↦ not_not.1 fun hxs ↦ hx.2 ⟨hx.1, hxs⟩

/-- **The Baire category theorem for a cover of a subset.** Let `P` be a nonempty set that is a
Baire space in the subspace topology, for example a locally closed set in a locally compact
Hausdorff space. If `P` is covered by countably many sets `F i` whose traces on `P` are closed in
`P`, then one of the sets `F i` contains a nonempty relatively open part `V ∩ P` of `P`. -/
theorem Set.Nonempty.exists_isOpen_inter_subset_of_subset_iUnion {X ι : Type*}
    [TopologicalSpace X] [Countable ι] {P : Set X} [BaireSpace P] (hne : P.Nonempty) {F : ι → Set X}
    (hF : ∀ i, IsClosed ((↑) ⁻¹' F i : Set P)) (hcov : P ⊆ ⋃ i, F i) :
    ∃ i, ∃ V, IsOpen V ∧ (V ∩ P).Nonempty ∧ V ∩ P ⊆ F i := by
  have := hne.to_subtype
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hF
    (by rw [← preimage_iUnion]; exact eq_univ_of_forall fun p ↦ hcov p.property)
  obtain ⟨V, hV, hVF⟩ := isOpen_induced_iff.1 (isOpen_interior (s := ((↑) ⁻¹' F i : Set P)))
  refine ⟨i, V, hV, ⟨p, (Set.ext_iff.1 hVF p).2 hp, p.property⟩, fun q hq ↦ ?_⟩
  have hq' : (⟨q, hq.2⟩ : P) ∈ interior ((↑) ⁻¹' F i : Set P) := (Set.ext_iff.1 hVF _).1 hq.1
  exact mem_preimage.1 (interior_subset hq')

/-- **The Baire category theorem for a cover of an open set.** In a Baire space, if a nonempty
open set `W` is covered by countably many closed sets, then the interior of one of them meets `W`.
For `W = univ` this is `nonempty_interior_of_iUnion_of_closed`. -/
theorem IsOpen.exists_inter_interior_nonempty_of_subset_iUnion {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {W : Set X} (hW : IsOpen W) (hne : W.Nonempty) {f : ι → Set X}
    (hf : ∀ i, IsClosed (f i)) (hcov : W ⊆ ⋃ i, f i) : ∃ i, (W ∩ interior (f i)).Nonempty := by
  have := hW.baireSpace
  obtain ⟨i, V, hV, ⟨x, hxV, hxW⟩, hVW⟩ := hne.exists_isOpen_inter_subset_of_subset_iUnion
    (fun i ↦ (hf i).preimage continuous_subtypeVal) hcov
  exact ⟨i, x, hxW, mem_interior.2 ⟨V ∩ W, hVW, hV.inter hW, hxV, hxW⟩⟩

/-- **Being a Baire space is a local property.** If every point of `X` has an open neighbourhood
which is a Baire space, then `X` is a Baire space. The converse is `IsOpen.baireSpace`. -/
theorem BaireSpace.of_forall_exists_isOpen {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ BaireSpace U) : BaireSpace X := by
  refine ⟨fun f hf hfd ↦ dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ ↦ ?_⟩
  -- An open neighbourhood `U` of `x` is a Baire space, so `⋂ n, f n` is dense in it.
  obtain ⟨U, hU, hxU, _⟩ := h x
  obtain ⟨y, hyV, hy⟩ := (dense_iInter_of_isOpen_nat
    (fun n ↦ (hf n).preimage continuous_subtypeVal)
    (fun n ↦ (hfd n).preimage hU.isOpenMap_subtypeVal)).inter_open_nonempty _
      (hV.preimage continuous_subtypeVal) ⟨⟨x, hxU⟩, hx⟩
  exact ⟨y, hyV, mem_iInter.2 fun n ↦ mem_iInter.1 hy n⟩

namespace TauCeti

/-- Meagreness is invariant under eventual equality with respect to `residual X`. -/
theorem isMeagre_congr {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s =ᶠ[residual X] t) : IsMeagre s ↔ IsMeagre t :=
  ⟨fun hs => hs.congr h, fun ht => ht.congr h.symm⟩

/-- A countable union is meagre exactly when each member is. -/
@[simp]
theorem isMeagre_iUnion_iff {X : Type*} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {s : ι → Set X} : IsMeagre (⋃ i, s i) ↔ ∀ i, IsMeagre (s i) := by
  simp only [IsMeagre, compl_iUnion, countable_iInter_mem]

/-- **Banach's category theorem** (relative form): in any topological space, if `s` meets every
open set in `U` in a meagre set, then `s ∩ ⋃₀ U` is meagre (Kechris, *Classical Descriptive Set
Theory*, Theorem 8.29). -/
theorem isMeagre_inter_sUnion_of_isOpen {X : Type*} [TopologicalSpace X] {s : Set X}
    {U : Set (Set X)} (hU : ∀ V ∈ U, IsOpen V) (hm : ∀ V ∈ U, IsMeagre (s ∩ V)) :
    IsMeagre (s ∩ ⋃₀ U) := by
  have hseq (V : U) : ∃ A : ℕ → Set X, (∀ n, IsNowhereDense (A n)) ∧ s ∩ V.val ⊆ ⋃ n, A n := by
    obtain ⟨S, hSnd, hSc, hSsub⟩ :=
      isMeagre_iff_countable_union_isNowhereDense.1 (hm V.val V.property)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ isNowhereDense_empty, by simpa using hSsub⟩
    · obtain ⟨A, rfl⟩ := hSc.exists_eq_range hne
      exact ⟨A, fun n ↦ hSnd _ (mem_range_self n), by simpa [sUnion_range] using hSsub⟩
  choose A hAnd hAsub using hseq
  let wf := (WellOrderingRel.isWellOrder (α := U)).wf
  let piece (V : U) (n : ℕ) : Set X :=
    {x ∈ A V n | x ∈ V.val ∧ ∀ W : U, WellOrderingRel W V → x ∉ W.val}
  let B (n : ℕ) : Set X := ⋃ V : U, piece V n
  refine (isMeagre_iUnion (f := B) fun n : ℕ ↦ ?_).mono ?_
  · refine IsNowhereDense.isMeagre <|
      isNowhereDense_iff_disjoint.2 (Set.disjoint_left.2 fun y hyB hyO ↦ ?_)
    obtain ⟨V₁, -, hyV₁, -⟩ := mem_iUnion.1 hyB
    let S : Set U := {V : U | (interior (closure (B n)) ∩ V.val).Nonempty}
    have hSne : S.Nonempty := ⟨V₁, y, hyO, hyV₁⟩
    let V₀ : U := wf.min S hSne
    have hV₀ : (interior (closure (B n)) ∩ V₀.val).Nonempty := wf.min_mem S hSne
    have hsub : interior (closure (B n)) ∩ V₀.val ∩ B n ⊆ A V₀ n := by
      rintro z ⟨⟨hzO, hzV₀⟩, hzB⟩
      obtain ⟨V, hzA, hzV, hmin⟩ := mem_iUnion.1 hzB
      rcases trichotomous_of WellOrderingRel V V₀ with hlt | rfl | hgt
      · exact absurd hlt (wf.not_lt_min S ⟨z, hzO, hzV⟩)
      · exact hzA
      · exact absurd hzV₀ (hmin V₀ hgt)
    have hopen : IsOpen (interior (closure (B n)) ∩ V₀.val) :=
      isOpen_interior.inter (hU V₀.val V₀.property)
    have hcl : interior (closure (B n)) ∩ V₀.val ⊆ closure (A V₀ n) :=
      (subset_inter Subset.rfl (inter_subset_left.trans interior_subset)).trans
        (hopen.inter_closure.trans (closure_mono hsub))
    obtain ⟨z, hz, hznot⟩ := (hAnd V₀ n).closure.exists_mem_notMem hopen hV₀
    exact hznot (hcl hz)
  · rintro x ⟨hxs, hxU⟩
    let T : Set U := {V : U | x ∈ V.val}
    obtain ⟨V, hVU, hxV⟩ := mem_sUnion.1 hxU
    have hTne : T.Nonempty := ⟨⟨V, hVU⟩, hxV⟩
    let V₀ : U := wf.min T hTne
    have hxV₀ : x ∈ V₀.val := wf.min_mem T hTne
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hAsub V₀ ⟨hxs, hxV₀⟩)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨V₀, hxn, hxV₀, fun W hW hxW ↦ wf.not_lt_min T hxW hW⟩⟩

/-- **Banach's category theorem**: in any topological space, an arbitrary union of meagre open
sets is meagre. -/
theorem isMeagre_sUnion_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (hU : ∀ V ∈ U, IsOpen V) (hm : ∀ V ∈ U, IsMeagre V) : IsMeagre (⋃₀ U) := by
  simpa using isMeagre_inter_sUnion_of_isOpen (s := univ) hU (by simpa using hm)

end TauCeti
