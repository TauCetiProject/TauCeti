/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import TauCeti.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.PiNat

/-!
# The Baire envelope, Banach's category theorem, and Suslin closure

For a subset `s` of a topological space `X`, let `TauCeti.meagreOpen s` be the union of all open
sets `V` such that `s ∩ V` is meagre. In a second-countable space, `s ∩ meagreOpen s` is itself
meagre; taking `s = Set.univ` yields Banach's category theorem for open covers by meagre sets
(`TauCeti.isMeagre_sUnion_of_isOpen`).

The **Baire envelope** (or Baire-measurable hull) of `s` is
`TauCeti.baireEnvelope s = (TauCeti.meagreOpen s)ᶜ ∪ s`.
It satisfies:

* `s ⊆ baireEnvelope s ⊆ closure s`, and `baireEnvelope s = s` when `s` is closed;
* in a second-countable space, `baireEnvelope s` differs from the closed set `(meagreOpen s)ᶜ`
  by a meagre set, and hence has the Baire property (`TauCeti.baireMeasurableSet_baireEnvelope`);
* **minimality modulo meagre sets** (`TauCeti.isMeagre_baireEnvelope_sdiff`): if `t ⊇ s` has the
  Baire property, then `baireEnvelope s \ t` is meagre.

Using the Baire envelope, the file proves **Nikodym's theorem** that the class of sets with the
Baire property is closed under the Suslin operation `𝒜` (`TauCeti.baireMeasurableSet_suslin`), as
well as a closure-limit variant (`TauCeti.baireMeasurableSet_of_closure_suslin`) from which it
follows that the projection of any closed subset of `X × (ℕ → ℕ)` onto a second-countable space `X`
has the Baire property (`IsClosed.baireMeasurableSet_image_fst`).

## Main definitions

* `TauCeti.meagreOpen`: the union of all open sets meeting `s` in a meagre set.
* `TauCeti.baireEnvelope`: the Baire envelope `(meagreOpen s)ᶜ ∪ s` of a set `s`.

## Main results

* `TauCeti.isMeagre_inter_meagreOpen`: in a second-countable space, `s ∩ meagreOpen s` is meagre.
* `TauCeti.isMeagre_sUnion_of_isOpen`: Banach's category theorem in a second-countable space.
* `TauCeti.baireEnvelope_subset_closure` and `IsClosed.baireEnvelope_eq`: containment in the
  closure and fixed points.
* `TauCeti.baireMeasurableSet_baireEnvelope`: the Baire envelope has the Baire property.
* `TauCeti.isMeagre_baireEnvelope_sdiff`: minimality of the Baire envelope modulo meagre sets.
* `TauCeti.baireMeasurableSet_of_closure_suslin` and `TauCeti.baireMeasurableSet_suslin`:
  Suslin-operation closure of sets with the Baire property.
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

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### The largest open set meeting `s` in a meagre set -/

/-- The union of all open sets `V` such that `s ∩ V` is meagre. -/
def meagreOpen (s : Set X) : Set X :=
  ⋃₀ {V : Set X | IsOpen V ∧ IsMeagre (s ∩ V)}

/-- `meagreOpen s` is open. -/
theorem isOpen_meagreOpen (s : Set X) : IsOpen (meagreOpen s) :=
  isOpen_sUnion fun _ hV => hV.1

/-- Every open set meeting `s` in a meagre set is contained in `meagreOpen s`. -/
theorem subset_meagreOpen {s V : Set X} (hV : IsOpen V) (hm : IsMeagre (s ∩ V)) :
    V ⊆ meagreOpen s :=
  subset_sUnion_of_mem ⟨hV, hm⟩

/-- Membership characterization for `meagreOpen`. -/
theorem mem_meagreOpen_iff {s : Set X} {x : X} :
    x ∈ meagreOpen s ↔ ∃ V, IsOpen V ∧ IsMeagre (s ∩ V) ∧ x ∈ V := by
  simp [meagreOpen, mem_sUnion, and_assoc]

/-- `meagreOpen` is antitone with respect to set inclusion. -/
theorem meagreOpen_anti : Antitone (meagreOpen : Set X → Set X) := by
  intro s t hst x hx
  obtain ⟨V, hV, hm, hxV⟩ := mem_meagreOpen_iff.1 hx
  exact mem_meagreOpen_iff.2 ⟨V, hV, hm.mono (inter_subset_inter_left V hst), hxV⟩

/-- The meagre open union of the empty set is the whole space. -/
@[simp]
theorem meagreOpen_empty : meagreOpen (∅ : Set X) = univ :=
  eq_univ_of_univ_subset (subset_meagreOpen isOpen_univ (by simp [IsMeagre]))

/-- `meagreOpen s` is the union of the basic open sets meeting `s` in a meagre set. -/
theorem meagreOpen_eq_biUnion_basis {b : Set (Set X)} (hb : IsTopologicalBasis b) (s : Set X) :
    meagreOpen s = ⋃ V ∈ {V ∈ b | IsMeagre (s ∩ V)}, V := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨U, hU, hmU, hxU⟩ := mem_meagreOpen_iff.1 hx
    obtain ⟨V, hVb, hxV, hVU⟩ := hb.exists_subset_of_mem_open hxU hU
    exact mem_biUnion ⟨hVb, hmU.mono (inter_subset_inter_right s hVU)⟩ hxV
  · exact iUnion₂_subset fun V hV => subset_meagreOpen (hb.isOpen hV.1) hV.2

/-- In a second-countable space, `s ∩ meagreOpen s` is meagre. -/
theorem isMeagre_inter_meagreOpen [SecondCountableTopology X] (s : Set X) :
    IsMeagre (s ∩ meagreOpen s) := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  rw [meagreOpen_eq_biUnion_basis hb s, inter_iUnion₂]
  exact isMeagre_biUnion (hbc.mono fun _ h => (Set.mem_ofPred_eq ▸ h).1) fun _ hV => hV.2

/-- **Banach's category theorem** in a second-countable space: an arbitrary union of meagre open
sets is meagre. -/
theorem isMeagre_sUnion_of_isOpen [SecondCountableTopology X] {U : Set (Set X)}
    (hU : ∀ V ∈ U, IsOpen V) (hm : ∀ V ∈ U, IsMeagre V) : IsMeagre (⋃₀ U) :=
  (isMeagre_inter_meagreOpen (univ : Set X)).mono fun x hx => by
    obtain ⟨V, hVU, hxV⟩ := mem_sUnion.1 hx
    exact ⟨trivial, subset_meagreOpen (hU V hVU) (by simpa using hm V hVU) hxV⟩

/-! ### The Baire envelope -/

/-- The **Baire envelope** of `s`: the union of `(meagreOpen s)ᶜ` and `s`. -/
def baireEnvelope (s : Set X) : Set X :=
  (meagreOpen s)ᶜ ∪ s

/-- Unfolding lemma for `baireEnvelope`. -/
theorem baireEnvelope_def (s : Set X) : baireEnvelope s = (meagreOpen s)ᶜ ∪ s :=
  (rfl)

/-- The Baire envelope splits into the closed set `(meagreOpen s)ᶜ` and `s ∩ meagreOpen s`. -/
theorem baireEnvelope_eq_compl_union_inter (s : Set X) :
    baireEnvelope s = (meagreOpen s)ᶜ ∪ (s ∩ meagreOpen s) := by
  ext x
  simp only [baireEnvelope_def, mem_union, mem_compl_iff, mem_inter_iff]
  tauto

/-- Every set is contained in its Baire envelope. -/
theorem subset_baireEnvelope (s : Set X) : s ⊆ baireEnvelope s :=
  subset_union_right

/-- The Baire envelope is monotone with respect to set inclusion. -/
theorem baireEnvelope_mono : Monotone (baireEnvelope : Set X → Set X) :=
  fun _ _ hst => union_subset_union (compl_subset_compl.2 (meagreOpen_anti hst)) hst

/-- The Baire envelope of the empty set is empty. -/
@[simp]
theorem baireEnvelope_empty : baireEnvelope (∅ : Set X) = ∅ := by
  simp [baireEnvelope_def]

/-- The Baire envelope of `s` is contained in the closure of `s`. -/
theorem baireEnvelope_subset_closure (s : Set X) : baireEnvelope s ⊆ closure s := by
  refine union_subset (fun x hx => ?_) subset_closure
  by_contra hxc
  have hsub : (closure s)ᶜ ⊆ meagreOpen s :=
    subset_meagreOpen isClosed_closure.isOpen_compl <| by
      have hempty : s ∩ (closure s)ᶜ = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hy.2 (subset_closure hy.1)
      simp [hempty, IsMeagre]
  exact hx (hsub hxc)

/-- The Baire envelope does not change `meagreOpen`. -/
@[simp]
theorem meagreOpen_baireEnvelope (s : Set X) :
    meagreOpen (baireEnvelope s) = meagreOpen s := by
  refine Subset.antisymm (meagreOpen_anti (subset_baireEnvelope s)) ?_
  intro x hx
  obtain ⟨V, hV, hm, hxV⟩ := mem_meagreOpen_iff.1 hx
  have hVsub : V ⊆ meagreOpen s := subset_meagreOpen hV hm
  have heq : baireEnvelope s ∩ V = s ∩ V := by
    ext y
    simp only [baireEnvelope_def, mem_inter_iff, mem_union, mem_compl_iff]
    exact ⟨fun ⟨hy, hyV⟩ => ⟨hy.resolve_left (not_not.2 (hVsub hyV)), hyV⟩,
      fun ⟨hys, hyV⟩ => ⟨Or.inr hys, hyV⟩⟩
  exact mem_meagreOpen_iff.2 ⟨V, hV, heq ▸ hm, hxV⟩

/-- The Baire envelope is idempotent. -/
@[simp]
theorem baireEnvelope_baireEnvelope (s : Set X) :
    baireEnvelope (baireEnvelope s) = baireEnvelope s := by
  rw [baireEnvelope_def, meagreOpen_baireEnvelope, baireEnvelope_def, ← union_assoc, union_self]

/-- In a second-countable space, `baireEnvelope s` equals `(meagreOpen s)ᶜ` modulo meagre sets.
-/
theorem baireEnvelope_residualEq_compl_meagreOpen [SecondCountableTopology X] (s : Set X) :
    baireEnvelope s =ᵇ (meagreOpen s)ᶜ := by
  rw [eventuallyEqSet_iff]
  filter_upwards [isMeagre_inter_meagreOpen s] with x hx
  simp only [mem_compl_iff, mem_inter_iff, not_and] at hx
  rw [baireEnvelope_def, mem_union, mem_compl_iff]
  exact ⟨fun h => h.elim id fun hxs => hx hxs, Or.inl⟩

/-- In a second-countable space, the Baire envelope of any set has the Baire property. -/
theorem baireMeasurableSet_baireEnvelope [SecondCountableTopology X] (s : Set X) :
    BaireMeasurableSet (baireEnvelope s) :=
  (isOpen_meagreOpen s).baireMeasurableSet.compl.congr
    (baireEnvelope_residualEq_compl_meagreOpen s).symm

/-- **Minimality of the Baire envelope modulo meagre sets** (Moschovakis DST 2H.4): if `t` has the
Baire property and contains `s`, then `baireEnvelope s \ t` is meagre. -/
theorem isMeagre_baireEnvelope_sdiff {s t : Set X} (ht : BaireMeasurableSet t) (hst : s ⊆ t) :
    IsMeagre (baireEnvelope s \ t) := by
  let S : Set X := (meagreOpen s)ᶜ \ t
  have hSeq : baireEnvelope s \ t = S := by
    ext x
    simp only [baireEnvelope_def, S, Set.mem_sdiff, mem_union, mem_compl_iff]
    exact ⟨fun ⟨h, hxt⟩ => ⟨h.resolve_right fun hs => hxt (hst hs), hxt⟩,
      fun ⟨h, hxt⟩ => ⟨Or.inl h, hxt⟩⟩
  rw [hSeq]
  have hSbm : BaireMeasurableSet S := (isOpen_meagreOpen s).baireMeasurableSet.compl.diff ht
  obtain ⟨G, hG, hSG⟩ := hSbm.residualEq_isOpen
  have hGS : IsMeagre (G \ S) := by
    rw [eventuallyEqSet_iff] at hSG
    exact mem_of_superset hSG fun x hx h => h.2 (hx.2 h.1)
  have hGsub : G ⊆ meagreOpen s :=
    subset_meagreOpen hG <| mem_of_superset hGS fun x h ⟨hxs, hxG⟩ =>
      h ⟨hxG, fun hxS => hxS.2 (hst hxs)⟩
  have hSGm : IsMeagre (S \ G) := by
    rw [eventuallyEqSet_iff] at hSG
    exact mem_of_superset hSG fun x hx h => h.2 (hx.1 h.1)
  exact mem_of_superset hSGm fun x h hxS => h ⟨hxS, fun hxG => hxS.1 (hGsub hxG)⟩

end TauCeti

/-- A closed set is equal to its own Baire envelope. -/
theorem IsClosed.baireEnvelope_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    TauCeti.baireEnvelope s = s :=
  Set.Subset.antisymm ((TauCeti.baireEnvelope_subset_closure s).trans_eq hs.closure_eq)
    (TauCeti.subset_baireEnvelope s)

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### Suslin closure and projections of closed sets -/

omit [TopologicalSpace X] in
/-- Recursive branch extraction: if `x ∈ A []` and every node containing `x` has a child
containing `x`, then some infinite branch `y : ℕ → ℕ` has all its initial segments in `{s | x ∈
A s}`. -/
private theorem exists_branch_of_step {A : List ℕ → Set X} {x : X}
    (h0 : x ∈ A []) (hstep : ∀ s : List ℕ, x ∈ A s → ∃ i : ℕ, x ∈ A (s ++ [i])) :
    ∃ y : ℕ → ℕ, ∀ n : ℕ, x ∈ A (List.ofFn fun i : Fin n => y i) := by
  let seq : ℕ → {s : List ℕ // x ∈ A s} :=
    Nat.rec ⟨[], h0⟩ fun _ cur =>
      ⟨cur.val ++ [(hstep cur.val cur.property).choose],
        (hstep cur.val cur.property).choose_spec⟩
  let y : ℕ → ℕ := fun n => (hstep (seq n).val (seq n).property).choose
  have hval (n : ℕ) : (seq n).val = List.ofFn fun i : Fin n => y i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsucc : (seq (n + 1)).val = (seq n).val ++ [y n] := rfl
      rw [hsucc, ih, List.ofFn_succ', List.concat_eq_append]
  exact ⟨y, fun n => hval n ▸ (seq n).property⟩

/-- In a second-countable space, if a family `F : List ℕ → Set X` refines at every step and every
branch's intersection of closures lies in `F []`, then `baireEnvelope (F []) \ F []` is meagre. -/
theorem isMeagre_baireEnvelope_sdiff_of_closure_suslin [SecondCountableTopology X]
    {F : List ℕ → Set X}
    (hcov : ∀ s, F s ⊆ ⋃ i : ℕ, F (s ++ [i]))
    (hlim : ∀ y : ℕ → ℕ, (⋂ n : ℕ, closure (F (List.ofFn fun i : Fin n => y i))) ⊆ F []) :
    IsMeagre (baireEnvelope (F []) \ F []) := by
  let M : Set X := ⋃ s : List ℕ, baireEnvelope (F s) \ ⋃ i : ℕ, baireEnvelope (F (s ++ [i]))
  have hM : IsMeagre M := isMeagre_iUnion fun s =>
    isMeagre_baireEnvelope_sdiff
      (BaireMeasurableSet.iUnion fun i => baireMeasurableSet_baireEnvelope (F (s ++ [i])))
      ((hcov s).trans (iUnion_mono fun i => subset_baireEnvelope (F (s ++ [i]))))
  refine mem_of_superset hM fun x hxM ⟨hx0, hxn⟩ => ?_
  have hstep (s : List ℕ) (hxs : x ∈ baireEnvelope (F s)) :
      ∃ i : ℕ, x ∈ baireEnvelope (F (s ++ [i])) := by
    by_contra hno
    exact hxM (mem_iUnion.2 ⟨s, hxs, by simpa [mem_iUnion] using hno⟩)
  obtain ⟨y, hy⟩ := exists_branch_of_step (A := fun s => baireEnvelope (F s)) hx0 hstep
  exact hxn (hlim y (mem_iInter.2 fun n => baireEnvelope_subset_closure _ (hy n)))

/-- In a second-countable space, a set whose Baire envelope exceeds it only by a meagre set has
the Baire property. -/
theorem baireMeasurableSet_of_isMeagre_baireEnvelope_sdiff [SecondCountableTopology X] {s : Set X}
    (hm : IsMeagre (baireEnvelope s \ s)) : BaireMeasurableSet s :=
  (baireMeasurableSet_baireEnvelope s).congr <| by
    rw [eventuallyEqSet_iff]
    filter_upwards [hm] with x hx
    exact ⟨fun h => by_contra fun hnot => hx ⟨h, hnot⟩, fun h => subset_baireEnvelope _ h⟩

/-- Closure-limit form of Suslin's theorem for the Baire property. -/
theorem baireMeasurableSet_of_closure_suslin [SecondCountableTopology X] {F : List ℕ → Set X}
    (hcov : ∀ s, F s ⊆ ⋃ i : ℕ, F (s ++ [i]))
    (hlim : ∀ y : ℕ → ℕ, (⋂ n : ℕ, closure (F (List.ofFn fun i : Fin n => y i))) ⊆ F []) :
    BaireMeasurableSet (F []) :=
  baireMeasurableSet_of_isMeagre_baireEnvelope_sdiff
    (isMeagre_baireEnvelope_sdiff_of_closure_suslin hcov hlim)

/-- **Nikodym's theorem**: in a second-countable space, the class of sets with the Baire property
is closed under the Suslin operation. -/
theorem baireMeasurableSet_suslin [SecondCountableTopology X] {B : List ℕ → Set X}
    (hB : ∀ s, BaireMeasurableSet (B s)) :
    BaireMeasurableSet (⋃ y : ℕ → ℕ, ⋂ n : ℕ, B (List.ofFn fun i : Fin n => y i)) := by
  let A : List ℕ → Set X := fun s =>
    ⋃ y ∈ {y : ℕ → ℕ | List.ofFn (fun i : Fin s.length => y i) = s},
      ⋂ n : ℕ, B (List.ofFn fun i : Fin n => y i)
  have hA_nil : A [] = ⋃ y : ℕ → ℕ, ⋂ n : ℕ, B (List.ofFn fun i : Fin n => y i) := by
    ext x
    simp [A]
  have hA_cov (s : List ℕ) : A s ⊆ ⋃ i : ℕ, A (s ++ [i]) := by
    intro x hx
    obtain ⟨y, hy, hxB⟩ := mem_iUnion₂.1 hx
    refine mem_iUnion.2 ⟨y s.length, mem_iUnion₂.2 ⟨y, ?_, hxB⟩⟩
    rw [mem_ofPred_eq, List.length_append, List.length_singleton, List.ofFn_succ',
      List.concat_eq_append]
    exact congrArg (· ++ [y s.length]) hy
  have hA_sub (s : List ℕ) : A s ⊆ B s := by
    intro x hx
    obtain ⟨y, hy, hxB⟩ := mem_iUnion₂.1 hx
    have h := mem_iInter.1 hxB s.length
    rwa [hy] at h
  let M : Set X :=
    (⋃ s : List ℕ, baireEnvelope (A s) \ ⋃ i : ℕ, baireEnvelope (A (s ++ [i]))) ∪
      (⋃ s : List ℕ, baireEnvelope (A s) \ B s)
  have hM : IsMeagre M :=
    (isMeagre_iUnion fun s => isMeagre_baireEnvelope_sdiff
      (BaireMeasurableSet.iUnion fun i => baireMeasurableSet_baireEnvelope (A (s ++ [i])))
      ((hA_cov s).trans (iUnion_mono fun i => subset_baireEnvelope (A (s ++ [i]))))).union
    (isMeagre_iUnion fun s => isMeagre_baireEnvelope_sdiff (hB s) (hA_sub s))
  rw [← hA_nil]
  refine baireMeasurableSet_of_isMeagre_baireEnvelope_sdiff <|
    mem_of_superset hM fun x hxM ⟨hx0, hxn⟩ => ?_
  have hstep (s : List ℕ) (hxs : x ∈ baireEnvelope (A s)) :
      ∃ i : ℕ, x ∈ baireEnvelope (A (s ++ [i])) := by
    by_contra hno
    exact hxM (Or.inl (mem_iUnion.2 ⟨s, hxs, by simpa [mem_iUnion] using hno⟩))
  obtain ⟨y, hy⟩ := exists_branch_of_step (A := fun s => baireEnvelope (A s)) hx0 hstep
  have hxy : x ∈ ⋂ n : ℕ, B (List.ofFn fun i : Fin n => y i) :=
    mem_iInter.2 fun n => by_contra fun hnot => hxM (Or.inr (mem_iUnion.2 ⟨_, hy n, hnot⟩))
  exact hxn (hA_nil.symm ▸ mem_iUnion.2 ⟨y, hxy⟩)

end TauCeti

/-- In a second-countable space `X`, the projection of any closed subset of `X × (ℕ → ℕ)` onto `X`
has the Baire property (Moschovakis DST 2H.5). -/
theorem IsClosed.baireMeasurableSet_image_fst {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {F : Set (X × (ℕ → ℕ))} (hF : IsClosed F) :
    BaireMeasurableSet (Prod.fst '' F) := by
  let A : List ℕ → Set X := fun s =>
    Prod.fst '' (F ∩ (univ ×ˢ {y : ℕ → ℕ | List.ofFn (fun i : Fin s.length => y i) = s}))
  have hA_nil : A [] = Prod.fst '' F := by
    ext x
    simp [A]
  have hA_cov (s : List ℕ) : A s ⊆ ⋃ i : ℕ, A (s ++ [i]) := by
    rintro x ⟨⟨x', y⟩, ⟨hpF, -, hy⟩, rfl⟩
    refine mem_iUnion.2 ⟨y s.length, (x', y), ⟨hpF, trivial, ?_⟩, rfl⟩
    rw [mem_ofPred_eq, List.length_append, List.length_singleton, List.ofFn_succ',
      List.concat_eq_append]
    exact congrArg (· ++ [y s.length]) hy
  have hA_lim (y : ℕ → ℕ) :
      (⋂ n : ℕ, closure (A (List.ofFn fun i : Fin n => y i))) ⊆ A [] := by
    intro x hx
    rw [hA_nil]
    refine ⟨(x, y), ?_, rfl⟩
    rw [← hF.closure_eq, mem_closure_iff]
    intro W hW hxyW
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hW x y hxyW
    obtain ⟨_, ⟨z, n, rfl⟩, hyz, hsubV⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hyV hV
    have hcyl : PiNat.cylinder z n = PiNat.cylinder y n :=
      (PiNat.mem_cylinder_iff_eq.1 hyz).symm
    have hxn : x ∈ closure (A (List.ofFn fun i : Fin n => y i)) := mem_iInter.1 hx n
    obtain ⟨x', hx'U, ⟨⟨x'', y'⟩, ⟨hpF, -, hy'⟩, rfl⟩⟩ := mem_closure_iff.1 hxn U hU hxU
    refine ⟨(x'', y'), hUV ⟨hx'U, hsubV ?_⟩, hpF⟩
    rw [hcyl, PiNat.mem_cylinder_iff]
    have hy'' := by simpa [List.length_ofFn, List.ofFn_inj, funext_iff] using hy'
    exact fun i hi => hy'' ⟨i, hi⟩
  rw [← hA_nil]
  exact TauCeti.baireMeasurableSet_of_closure_suslin hA_cov hA_lim
