/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Bases
public import TauCeti.MeasureTheory.MeasurableSpace.Souslin
import TauCeti.Data.List.OfFn
import TauCeti.Topology.Baire.Lemmas
import TauCeti.Topology.Instances.CantorSpace

/-!
# The Baire envelope and Souslin closure

For a subset `s` of a topological space `X`, let `Set.meagreOpen s` be the union of all open
sets `V` such that `s ∩ V` is meagre. By Banach's category theorem
(`TauCeti.isMeagre_inter_sUnion_of_isOpen` in `TauCeti.Topology.Baire.Lemmas`), `s ∩ s.meagreOpen`
is itself meagre in any topological space.

The **Baire envelope** (or Baire-measurable hull) of `s` is
`Set.baireEnvelope s = s.meagreOpenᶜ ∪ s`.
It satisfies:

* `s ⊆ s.baireEnvelope ⊆ closure s`, and `s.baireEnvelope = s` when `s` is closed
  (`IsClosed.baireEnvelope_eq`);
* in any topological space, `s.baireEnvelope` differs from the closed set `s.meagreOpenᶜ` by a
  meagre set, and hence has the Baire property (`Set.baireMeasurableSet_baireEnvelope`);
* **minimality modulo meagre sets** (`BaireMeasurableSet.isMeagre_baireEnvelope_sdiff`): if
  `t ⊇ s` has the Baire property, then `s.baireEnvelope \ t` is meagre.

Using the Baire envelope, the file proves **Nikodym's theorem** that the class of sets with the
Baire property is closed under the Souslin operation
(`TauCeti.baireMeasurableSet_souslinOperation`), as well as a closure-limit variant
(`TauCeti.baireMeasurableSet_of_closure_suslin`) from which it follows that the projection of any
closed subset of `X × (ℕ → ℕ)` onto any topological space `X` has the Baire property
(`IsClosed.baireMeasurableSet_image_fst`).

## Main definitions

* `Set.meagreOpen`: the union of all open sets meeting `s` in a meagre set.
* `Set.baireEnvelope`: the Baire envelope `s.meagreOpenᶜ ∪ s` of a set `s`.

## Main results

* `Set.isMeagre_inter_meagreOpen`: in any topological space, `s ∩ s.meagreOpen` is meagre.
* `Set.baireEnvelope_subset_closure` and `IsClosed.baireEnvelope_eq`: containment in the
  closure and fixed points.
* `Set.baireMeasurableSet_baireEnvelope`: the Baire envelope has the Baire property.
* `BaireMeasurableSet.isMeagre_baireEnvelope_sdiff`: minimality of the Baire envelope modulo
  meagre sets.
* `TauCeti.baireMeasurableSet_souslinOperation` and `TauCeti.baireMeasurableSet_of_closure_suslin`:
  Souslin-operation closure of sets with the Baire property.
* `IsClosed.baireMeasurableSet_image_fst`: projections of closed subsets of `X × (ℕ → ℕ)` have
  the Baire property.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, 2H.4 and 2H.5.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Sections 8.C, 8.H, and 29.E.
-/

public section

open Filter Set TopologicalSpace

open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-! ### The largest open set meeting `s` in a meagre set -/

namespace Set

/-- The union of all open sets `V` such that `s ∩ V` is meagre. -/
def meagreOpen (s : Set X) : Set X :=
  ⋃₀ {V : Set X | IsOpen V ∧ IsMeagre (s ∩ V)}

/-- Unfolding lemma for `Set.meagreOpen`. -/
theorem meagreOpen_def (s : Set X) :
    s.meagreOpen = ⋃₀ {V : Set X | IsOpen V ∧ IsMeagre (s ∩ V)} := (rfl)

/-- `s.meagreOpen` is open. -/
@[simp]
theorem isOpen_meagreOpen (s : Set X) : IsOpen s.meagreOpen :=
  isOpen_sUnion fun _ hV ↦ hV.1

/-- Membership characterization for `Set.meagreOpen`. -/
theorem mem_meagreOpen_iff {s : Set X} {x : X} :
    x ∈ s.meagreOpen ↔ ∃ V, IsOpen V ∧ IsMeagre (s ∩ V) ∧ x ∈ V := by
  simp [meagreOpen, mem_sUnion, and_assoc]

/-- `Set.meagreOpen` is antitone with respect to set inclusion. -/
theorem meagreOpen_anti : Antitone (meagreOpen : Set X → Set X) := by
  intro s t hst x hx
  obtain ⟨V, hV, hm, hxV⟩ := mem_meagreOpen_iff.1 hx
  exact mem_meagreOpen_iff.2 ⟨V, hV, hm.mono (inter_subset_inter_left V hst), hxV⟩

/-- The meagre open union of the empty set is the whole space. -/
@[simp]
theorem meagreOpen_empty : (∅ : Set X).meagreOpen = univ :=
  eq_univ_of_univ_subset (subset_sUnion_of_mem ⟨isOpen_univ, by simp [IsMeagre]⟩)

/-- In any topological space, `s ∩ s.meagreOpen` is meagre. -/
theorem isMeagre_inter_meagreOpen (s : Set X) : IsMeagre (s ∩ s.meagreOpen) :=
  TauCeti.isMeagre_inter_sUnion_of_isOpen (fun _ hV ↦ hV.1) (fun _ hV ↦ hV.2)

end Set

/-- Every open set meeting `s` in a meagre set is contained in `s.meagreOpen`. -/
theorem IsOpen.subset_meagreOpen {s V : Set X} (hV : IsOpen V) (hm : IsMeagre (s ∩ V)) :
    V ⊆ s.meagreOpen :=
  subset_sUnion_of_mem ⟨hV, hm⟩

/-- `s.meagreOpen` is the union of the basic open sets meeting `s` in a meagre set. -/
theorem TopologicalSpace.IsTopologicalBasis.meagreOpen_eq_biUnion {b : Set (Set X)}
    (hb : IsTopologicalBasis b) (s : Set X) :
    s.meagreOpen = ⋃ V ∈ {V ∈ b | IsMeagre (s ∩ V)}, V := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨U, hU, hmU, hxU⟩ := Set.mem_meagreOpen_iff.1 hx
    obtain ⟨V, hVb, hxV, hVU⟩ := hb.exists_subset_of_mem_open hxU hU
    exact mem_biUnion ⟨hVb, hmU.mono (inter_subset_inter_right s hVU)⟩ hxV
  · exact iUnion₂_subset fun V hV ↦ (hb.isOpen hV.1).subset_meagreOpen hV.2

/-! ### The Baire envelope -/

namespace Set

/-- The **Baire envelope** of `s`: the union of `s.meagreOpenᶜ` and `s`. -/
def baireEnvelope (s : Set X) : Set X :=
  s.meagreOpenᶜ ∪ s

/-- Unfolding lemma for `Set.baireEnvelope`. -/
theorem baireEnvelope_def (s : Set X) : s.baireEnvelope = s.meagreOpenᶜ ∪ s :=
  (rfl)

/-- Membership characterization for `Set.baireEnvelope`. -/
theorem mem_baireEnvelope_iff {s : Set X} {x : X} :
    x ∈ s.baireEnvelope ↔ x ∉ s.meagreOpen ∨ x ∈ s := by
  simp [baireEnvelope_def]

/-- The Baire envelope splits into the closed set `s.meagreOpenᶜ` and `s ∩ s.meagreOpen`. -/
theorem baireEnvelope_eq_compl_union_inter (s : Set X) :
    s.baireEnvelope = s.meagreOpenᶜ ∪ (s ∩ s.meagreOpen) := by
  rw [baireEnvelope_def, ← sdiff_compl, union_sdiff_self]

/-- Every set is contained in its Baire envelope. -/
theorem subset_baireEnvelope (s : Set X) : s ⊆ s.baireEnvelope :=
  subset_union_right

/-- The Baire envelope is monotone with respect to set inclusion. -/
theorem baireEnvelope_mono : Monotone (baireEnvelope : Set X → Set X) :=
  fun _ _ hst ↦ union_subset_union (compl_subset_compl.2 (meagreOpen_anti hst)) hst

/-- The Baire envelope of `s` is contained in the closure of `s`. -/
theorem baireEnvelope_subset_closure (s : Set X) : s.baireEnvelope ⊆ closure s := by
  refine union_subset (fun x hx ↦ ?_) subset_closure
  by_contra hxc
  have hsub : (closure s)ᶜ ⊆ s.meagreOpen :=
    isClosed_closure.isOpen_compl.subset_meagreOpen <| by
      simp [(disjoint_compl_right_iff_subset.2 subset_closure).inter_eq, IsMeagre]
  exact hx (hsub hxc)

/-- The Baire envelope does not change `meagreOpen`. -/
@[simp]
theorem meagreOpen_baireEnvelope (s : Set X) :
    s.baireEnvelope.meagreOpen = s.meagreOpen := by
  refine Subset.antisymm (meagreOpen_anti s.subset_baireEnvelope) ?_
  intro x hx
  obtain ⟨V, hV, hm, hxV⟩ := mem_meagreOpen_iff.1 hx
  have hVsub : V ⊆ s.meagreOpen := hV.subset_meagreOpen hm
  have heq : s.baireEnvelope ∩ V = s ∩ V := by
    rw [baireEnvelope_def, union_inter_distrib_right,
      (disjoint_compl_left_iff_subset.2 hVsub).inter_eq, empty_union]
  exact mem_meagreOpen_iff.2 ⟨V, hV, heq ▸ hm, hxV⟩

/-- The Baire envelope is idempotent. -/
@[simp]
theorem baireEnvelope_baireEnvelope (s : Set X) :
    s.baireEnvelope.baireEnvelope = s.baireEnvelope := by
  rw [baireEnvelope_def, meagreOpen_baireEnvelope, baireEnvelope_def, ← union_assoc, union_self]

/-- In any topological space, `s.baireEnvelope` equals `s.meagreOpenᶜ` modulo meagre sets. -/
theorem baireEnvelope_residualEq_compl_meagreOpen (s : Set X) :
    s.baireEnvelope =ᵇ s.meagreOpenᶜ := by
  rw [baireEnvelope_eq_compl_union_inter]
  simpa only [union_empty] using
    EventuallyEqSet.rfl.union (eventuallyEqSet_empty.2 s.isMeagre_inter_meagreOpen)

/-- In any topological space, the Baire envelope of any set has the Baire property. -/
theorem baireMeasurableSet_baireEnvelope (s : Set X) :
    BaireMeasurableSet s.baireEnvelope :=
  s.isOpen_meagreOpen.baireMeasurableSet.compl.congr
    s.baireEnvelope_residualEq_compl_meagreOpen.symm

end Set

/-- **Minimality of the Baire envelope modulo meagre sets** (Moschovakis DST 2H.4): if `t` has the
Baire property and contains `s`, then `s.baireEnvelope \ t` is meagre. -/
theorem BaireMeasurableSet.isMeagre_baireEnvelope_sdiff {s t : Set X} (ht : BaireMeasurableSet t)
    (hst : s ⊆ t) : IsMeagre (s.baireEnvelope \ t) := by
  let S : Set X := s.meagreOpenᶜ \ t
  have hSeq : s.baireEnvelope \ t = S := by
    rw [Set.baireEnvelope_def, union_sdiff_distrib, sdiff_eq_empty.2 hst, union_empty]
  rw [hSeq]
  have hSbm : BaireMeasurableSet S := s.isOpen_meagreOpen.baireMeasurableSet.compl.diff ht
  obtain ⟨G, hG, hSG⟩ := hSbm.residualEq_isOpen
  have hGS : IsMeagre (G \ S) :=
    eventuallyEqSet_empty.1 <| by
      simpa only [Set.sdiff_self] using (EventuallyEqSet.rfl (s := G)).diff hSG
  have hGsub : G ⊆ s.meagreOpen :=
    hG.subset_meagreOpen <|
      IsMeagre.mono (s := G \ S) (t := s ∩ G)
        (fun _ ⟨hxs, hxG⟩ ↦ ⟨hxG, fun hxS ↦ hxS.2 (hst hxs)⟩) hGS
  have hSGm : IsMeagre (S \ G) :=
    eventuallyEqSet_empty.1 <| by
      simpa only [Set.sdiff_self] using hSG.diff (EventuallyEqSet.rfl (s := G))
  exact IsMeagre.mono (s := S \ G) (t := S) (fun _ hxS ↦ ⟨hxS, fun hxG ↦ hxS.1 (hGsub hxG)⟩) hSGm

/-- A closed set is equal to its own Baire envelope. -/
@[simp]
theorem IsClosed.baireEnvelope_eq {s : Set X} (hs : IsClosed s) : s.baireEnvelope = s :=
  Subset.antisymm (s.baireEnvelope_subset_closure.trans_eq hs.closure_eq) s.subset_baireEnvelope

/-- In any topological space, a set whose Baire envelope exceeds it only by a meagre set has the
Baire property. -/
theorem IsMeagre.baireMeasurableSet_of_baireEnvelope_sdiff {s : Set X}
    (hm : IsMeagre (s.baireEnvelope \ s)) : BaireMeasurableSet s := by
  rw [← sdiff_sdiff_cancel_left s.subset_baireEnvelope]
  exact s.baireMeasurableSet_baireEnvelope.diff hm.baireMeasurableSet

/-! ### Souslin closure and projections of closed sets -/

namespace TauCeti

/-- **Nikodym's theorem**: in any topological space, the class of sets with the Baire property is
closed under the Souslin operation. -/
theorem baireMeasurableSet_souslinOperation {B : List ℕ → Set X}
    (hB : ∀ s ≠ [], BaireMeasurableSet (B s)) :
    BaireMeasurableSet (souslinOperation B) := by
  let B' : List ℕ → Set X := fun s ↦ if s = [] then univ else B s
  have hB' (s : List ℕ) : BaireMeasurableSet (B' s) := by
    by_cases hs : s = []
    · simp [B', hs, isOpen_univ.baireMeasurableSet]
    · simpa [B', hs] using hB s hs
  have hcongr : souslinOperation B = souslinOperation B' :=
    souslinOperation_congr fun s hs ↦ by simp [B', hs]
  let A : List ℕ → Set X := fun s ↦
    ⋃ y ∈ PiNat.wordCylinder s, ⋂ n : ℕ, B' (List.ofFn fun i : Fin (n + 1) ↦ y i)
  have hA_nil : A [] = souslinOperation B' := by
    simp [A, souslinOperation_def]
  have hA_cov (s : List ℕ) : A s ⊆ ⋃ i : ℕ, A (s ++ [i]) := by
    simp only [A, ← PiNat.iUnion_wordCylinder_append_singleton s, biUnion_iUnion]
    exact Subset.rfl
  have hA_sub (s : List ℕ) : A s ⊆ B' s := by
    cases s with
    | nil => simp [B']
    | cons a t =>
      rintro x hx
      obtain ⟨y, hy, hxB⟩ := mem_iUnion₂.1 hx
      have h := mem_iInter.1 hxB t.length
      exact PiNat.ofFn_eq_iff_mem_wordCylinder.2 hy ▸ h
  let M : Set X :=
    (⋃ s : List ℕ, (A s).baireEnvelope \ ⋃ i : ℕ, (A (s ++ [i])).baireEnvelope) ∪
      (⋃ s : List ℕ, (A s).baireEnvelope \ B' s)
  have hM : IsMeagre M :=
    (isMeagre_iUnion fun s ↦
      (BaireMeasurableSet.iUnion fun i ↦
        (A (s ++ [i])).baireMeasurableSet_baireEnvelope).isMeagre_baireEnvelope_sdiff
        ((hA_cov s).trans (iUnion_mono fun i ↦ (A (s ++ [i])).subset_baireEnvelope))).union
    (isMeagre_iUnion fun s ↦ (hB' s).isMeagre_baireEnvelope_sdiff (hA_sub s))
  rw [hcongr, ← hA_nil]
  refine IsMeagre.baireMeasurableSet_of_baireEnvelope_sdiff <|
    hM.mono fun x ⟨hx0, hxn⟩ ↦ ?_
  by_contra hxM
  have hstep (s : List ℕ) (hxs : x ∈ (A s).baireEnvelope) :
      ∃ i : ℕ, x ∈ (A (s ++ [i])).baireEnvelope := by
    by_contra hno
    exact hxM (Or.inl (mem_iUnion.2 ⟨s, hxs, by simpa [mem_iUnion] using hno⟩))
  obtain ⟨y, hy⟩ := List.exists_forall_ofFn (P := fun s ↦ x ∈ (A s).baireEnvelope) hx0 hstep
  have hxy : x ∈ ⋂ n : ℕ, B' (List.ofFn fun i : Fin (n + 1) ↦ y i) :=
    mem_iInter.2 fun n ↦ by_contra fun hnot ↦ hxM (Or.inr (mem_iUnion.2 ⟨_, hy (n + 1), hnot⟩))
  exact hxn (hA_nil.symm ▸ mem_souslinOperation_iff.2 ⟨y, fun n ↦ mem_iInter.1 hxy n⟩)

/-- Closure-limit form of Souslin's theorem for the Baire property: in any topological space, if
each `F s` is covered by its immediate children `F (s ++ [i])` and every branch's intersection of
closures lies in `F []`, then `F []` has the Baire property. -/
theorem baireMeasurableSet_of_closure_suslin {F : List ℕ → Set X}
    (hcov : ∀ s, F s ⊆ ⋃ i : ℕ, F (s ++ [i]))
    (hlim : ∀ y : ℕ → ℕ, (⋂ n : ℕ, closure (F (List.ofFn fun i : Fin n ↦ y i))) ⊆ F []) :
    BaireMeasurableSet (F []) := by
  have hF_eq : F [] = closure (F []) ∩ souslinOperation (fun s ↦ closure (F s)) := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨y, hy⟩ := List.exists_forall_ofFn (P := fun s ↦ x ∈ F s) hx fun s hxs ↦
        mem_iUnion.1 (hcov s hxs)
      exact ⟨subset_closure hx,
        mem_souslinOperation_iff.2 ⟨y, fun n ↦ subset_closure (hy (n + 1))⟩⟩
    · rw [souslinOperation_def, inter_iUnion]
      refine iUnion_subset fun y ↦ ?_
      have h0 : closure (F (List.ofFn fun i : Fin 0 ↦ y i)) = closure (F []) := rfl
      rw [← h0, inter_iInter_nat_succ (fun n ↦ closure (F (List.ofFn fun i : Fin n ↦ y i)))]
      exact hlim y
  rw [hF_eq]
  have hcl (s : List ℕ) : BaireMeasurableSet (closure (F s)) := by
    simpa only [compl_compl] using isClosed_closure.isOpen_compl.baireMeasurableSet.compl
  exact (hcl []).inter (baireMeasurableSet_souslinOperation fun s _ ↦ hcl s)

/-- In any topological space, if each `F s` is covered by its immediate children `F (s ++ [i])` and
every branch's intersection of closures lies in `F []`, then `(F []).baireEnvelope \ F []` is
meagre. -/
theorem isMeagre_baireEnvelope_sdiff_of_closure_suslin {F : List ℕ → Set X}
    (hcov : ∀ s, F s ⊆ ⋃ i : ℕ, F (s ++ [i]))
    (hlim : ∀ y : ℕ → ℕ, (⋂ n : ℕ, closure (F (List.ofFn fun i : Fin n ↦ y i))) ⊆ F []) :
    IsMeagre ((F []).baireEnvelope \ F []) :=
  (baireMeasurableSet_of_closure_suslin hcov hlim).isMeagre_baireEnvelope_sdiff Subset.rfl

end TauCeti

/-- In any topological space `X`, the projection of any closed subset of `X × (ℕ → ℕ)` onto `X`
has the Baire property (Moschovakis DST 2H.5). -/
theorem IsClosed.baireMeasurableSet_image_fst {F : Set (X × (ℕ → ℕ))} (hF : IsClosed F) :
    BaireMeasurableSet (Prod.fst '' F) := by
  let A : List ℕ → Set X := fun s ↦ Prod.fst '' (F ∩ (univ ×ˢ PiNat.wordCylinder s))
  have hA_nil : A [] = Prod.fst '' F := by
    simp [A]
  have hA_cov (s : List ℕ) : A s ⊆ ⋃ i : ℕ, A (s ++ [i]) := by
    simp only [A, ← PiNat.iUnion_wordCylinder_append_singleton s, prod_iUnion, inter_iUnion,
      image_iUnion]
    exact Subset.rfl
  have hA_lim (y : ℕ → ℕ) :
      (⋂ n : ℕ, closure (A (List.ofFn fun i : Fin n ↦ y i))) ⊆ A [] := by
    intro x hx
    rw [hA_nil]
    refine ⟨(x, y), ?_, rfl⟩
    rw [← hF.closure_eq, mem_closure_iff]
    intro W hW hxyW
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hW x y hxyW
    obtain ⟨w, hyw, hwV⟩ := PiNat.exists_wordCylinder_subset_of_mem_nhds (hV.mem_nhds hyV)
    have hxn : x ∈ closure (A w) :=
      PiNat.ofFn_eq_iff_mem_wordCylinder.2 hyw ▸ mem_iInter.1 hx w.length
    obtain ⟨x', hx'U, ⟨⟨x'', y'⟩, ⟨hpF, -, hy'⟩, rfl⟩⟩ := mem_closure_iff.1 hxn U hU hxU
    exact ⟨(x'', y'), hUV ⟨hx'U, hwV hy'⟩, hpF⟩
  rw [← hA_nil]
  exact TauCeti.baireMeasurableSet_of_closure_suslin hA_cov hA_lim
