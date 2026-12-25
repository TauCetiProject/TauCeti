/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Graph

/-!
# Branch systems of disconnected labeled graphs

A block is a full subgraph with no arrows crossing its boundary. Projecting a
reflection list to a block preserves admissibility and intertwines the linear actions
on vectors extended by zero. Pulling back the terminal simple vector therefore
locates the entire branch in one block, even if intermediate vectors have mixed signs.

This reduces the finiteness criterion and count of Dowbor–Ringel–Simson, Theorem 1,
to connected graphs.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, pp. 236–237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

open Function

variable {W V : Type*} {H : LabeledGraph W} {G : LabeledGraph V} {e : W ↪ V}

/-- A label-preserving inclusion of a union of components, possibly empty. -/
structure IsBlock (H : LabeledGraph W) (G : LabeledGraph V) (e : W ↪ V) : Prop where
  /-- Internal labels agree. -/
  label (i j : W) : G.label (e i) (e j) = H.label i j
  /-- No arrow leaves the block. -/
  out (i : W) (j : V) : j ∉ Set.range e → G.label (e i) j = [0, 0]
  /-- No arrow enters the block. -/
  inc (i : W) (j : V) : j ∉ Set.range e → G.label j (e i) = [0, 0]

private theorem partialInv_eq_none {v : V} (hv : v ∉ Set.range e) :
    partialInv e v = none := by
  rw [Set.mem_range] at hv
  simp [partialInv, hv]

namespace IsBlock

variable (h : H.IsBlock G e)
include h

/-- Sinks can be detected inside the block. -/
theorem isSink_iff (i : W) :
    @Quiver.IsSink V G.toQuiver (e i) ↔ @Quiver.IsSink W H.toQuiver i := by
  rw [G.isSink_iff, H.isSink_iff]
  constructor
  · intro hs j
    rw [← h.label, hs]
  · intro hs j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      rw [h.label, hs]
    · exact h.out i j hj

variable [DecidableEq V] [DecidableEq W]

/-- Reflection inside the block rotates the same labels in both graphs. -/
theorem reflectAt (i : W) : (H.reflectAt i).IsBlock (G.reflectAt (e i)) e where
  label j k := by simp [LabeledGraph.reflectAt, h.label]
  out j k hk := by
    have hn : k ≠ e i := fun he => hk ⟨i, he.symm⟩
    simp [LabeledGraph.reflectAt, hn, h.out j k hk, h.inc j k hk]
  inc j k hk := by
    have hn : k ≠ e i := fun he => hk ⟨i, he.symm⟩
    simp [LabeledGraph.reflectAt, hn, h.out j k hk, h.inc j k hk]

omit [DecidableEq W] in
/-- Reflection outside the block leaves its labels unchanged. -/
theorem reflectAt_of_notMem {v : V} (hv : v ∉ Set.range e) :
    H.IsBlock (G.reflectAt v) e := by
  have hn (i : W) : e i ≠ v := fun he => hv ⟨i, he⟩
  constructor
  · intro i j
    rw [label_reflectAt_of_ne_of_ne _ (hn i) (hn j), h.label]
  · intro i j hj
    simp [LabeledGraph.reflectAt, hn, h.out i j hj, h.inc i j hj]
  · intro i j hj
    simp [LabeledGraph.reflectAt, hn, h.out i j hj, h.inc i j hj]

omit [DecidableEq V] [DecidableEq W] in
/-- An admissible list inside a block lifts along its inclusion. -/
theorem isSinkAdmissible_map (l : List W) (hl : Quiver.IsSinkAdmissible H.toQuiver l) :
    Quiver.IsSinkAdmissible G.toQuiver (l.map e) := by
  classical
  induction l generalizing H G with
  | nil => exact Quiver.isSinkAdmissible_nil _
  | cons i l ih =>
    rw [Quiver.isSinkAdmissible_cons, ← toQuiver_reflectAt] at hl
    rw [List.map_cons, Quiver.isSinkAdmissible_cons, ← toQuiver_reflectAt]
    exact ⟨(h.isSink_iff i).mpr hl.1, ih (h.reflectAt i) hl.2⟩

omit [DecidableEq V] [DecidableEq W] in
/-- Discarding all steps outside the block gives an admissible list. -/
theorem isSinkAdmissible_filterMap (l : List V) (hl : Quiver.IsSinkAdmissible G.toQuiver l) :
    Quiver.IsSinkAdmissible H.toQuiver (l.filterMap (partialInv e)) := by
  classical
  induction l generalizing H G with
  | nil => exact Quiver.isSinkAdmissible_nil _
  | cons v l ih =>
    rw [Quiver.isSinkAdmissible_cons, ← toQuiver_reflectAt] at hl
    by_cases hv : v ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hv
      rw [List.filterMap_cons, partialInv_left e.injective]
      exact Quiver.isSinkAdmissible_cons.mpr
        ⟨(h.isSink_iff i).mp hl.1, by rw [← toQuiver_reflectAt]; exact ih (h.reflectAt i) hl.2⟩
    · have hp := partialInv_eq_none hv
      rw [List.filterMap_cons, hp]
      exact ih (h.reflectAt_of_notMem hv) hl.2

variable [Fintype W] [Fintype V] {R : Type*} [CommRing R]

/-- Reflection inside the block commutes with extension by zero. -/
theorem reflection_extend (i : W) (x : W → R) :
    G.reflection (e i) (extend e x 0) = extend e (H.reflection i x) 0 := by
  funext v
  by_cases hv : v ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hv
    rw [e.injective.extend_apply]
    by_cases hj : j = i
    · subst j
      rw [reflection_apply_self, reflection_apply_self, e.injective.extend_apply]
      congr 1
      symm
      apply Finset.sum_of_injOn e e.injective.injOn
      · intro j hj
        simpa using hj
      · intro v hm hv
        have hn : v ∉ Set.range e := by
          rintro ⟨j, rfl⟩
          apply hv
          exact ⟨j, by simpa using hm, rfl⟩
        simp [extend_apply' (f := e) x 0 v hn]
      · intro j _
        rw [h.label, e.injective.extend_apply]
    · rw [reflection_apply_of_ne _ (e.injective.ne hj), e.injective.extend_apply,
        reflection_apply_of_ne _ hj]
  · have hn : v ≠ e i := fun he => hv ⟨i, he.symm⟩
    rw [reflection_apply_of_ne _ hn, extend_apply' _ _ _ hv, extend_apply' _ _ _ hv]

omit [DecidableEq W] [Fintype W] in
/-- Reflection outside the block fixes vectors supported on it. -/
theorem reflection_extend_of_notMem {v : V} (hv : v ∉ Set.range e) (x : W → R) :
    G.reflection v (extend e x 0) = extend e x 0 := by
  funext j
  by_cases hj : j = v
  · subst j
    rw [reflection_apply_self, extend_apply' (f := e) x 0 v hv]
    suffices ∑ j ∈ Finset.univ.erase v,
        ((G.label j v).headD 0 : R) * extend e x 0 j = 0 by rw [this]; simp
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [h.out i v hv]
    · simp [extend_apply' (f := e) x 0 j hj]
  · exact reflection_apply_of_ne _ hj _

/-- The linear action on a block uses exactly the subsequence of steps in it. -/
theorem reflectionList_extend (l : List V) (x : W → R) :
    G.reflectionList l (extend e x 0) =
      extend e (H.reflectionList (l.filterMap (partialInv e)) x) 0 := by
  induction l generalizing H G x with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hv
      simp only [List.filterMap_cons, partialInv_left e.injective, reflectionList_cons,
        LinearEquiv.trans_apply, h.reflection_extend, ih (h.reflectAt i)]
    · have hp := partialInv_eq_none hv
      simp only [List.filterMap_cons, hp, reflectionList_cons, LinearEquiv.trans_apply,
        h.reflection_extend_of_notMem hv, ih (h.reflectAt_of_notMem hv)]

/-- Extending a branch by zero gives a branch of the whole graph. -/
theorem extend_mem_branchSystem {x : W → ℤ} (hx : x ∈ H.branchSystem) :
    extend e x 0 ∈ G.branchSystem := by
  obtain ⟨hx, l, hl, i, hi⟩ := H.mem_branchSystem_iff.mp hx
  refine G.mem_branchSystem_iff.mpr ⟨?_, l.map e, h.isSinkAdmissible_map l hl, e i, ?_⟩
  · intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hv
      rw [e.injective.extend_apply]
      exact hx j
    · rw [extend_apply' _ _ _ hv]
  · have hm : (l.map e).filterMap (partialInv e) = l := by
      rw [List.filterMap_map,
        show partialInv e ∘ e = some from funext (partialInv_left e.injective),
        List.filterMap_some]
    rw [h.reflectionList_extend, hm, hi, e.injective.extend_single]

/-- A witness ending at a simple vector in the block comes from a branch there. -/
theorem exists_extend_of_reflectionList_eq_single {x : V → ℤ} (hx : 0 ≤ x)
    {l : List V} (hl : Quiver.IsSinkAdmissible G.toQuiver l) {i : W}
    (hi : G.reflectionList l x = Pi.single (e i) 1) :
    ∃ y ∈ H.branchSystem, extend e y 0 = x := by
  let m := l.filterMap (partialInv e)
  let y := (H.reflectionList m).symm (Pi.single i (1 : ℤ))
  have hy : H.reflectionList m y = Pi.single i 1 := LinearEquiv.apply_symm_apply _ _
  have he : extend e y 0 = x := by
    apply (G.reflectionList l).injective
    rw [h.reflectionList_extend, hy, e.injective.extend_single, hi]
  refine ⟨y, H.mem_branchSystem_iff.mpr ⟨?_, m, h.isSinkAdmissible_filterMap l hl, i, hy⟩, he⟩
  intro j
  rw [← e.injective.extend_apply y 0 j, he]
  exact hx (e j)

end IsBlock

section Partition

variable {ι : Type*} {U : ι → Type*} {B : ∀ i, LabeledGraph (U i)}
  {f : ∀ i, U i ↪ V} [Fintype V] [DecidableEq V]
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  (hb : ∀ i, (B i).IsBlock G (f i))
  (cover : ∀ v, ∃ i, v ∈ Set.range (f i))

include hb cover

/-- A cover by blocks suffices for the union formula. -/
theorem branchSystem_eq_iUnion :
    G.branchSystem = ⋃ i, (fun x : U i → ℤ => extend (f i) x 0) '' (B i).branchSystem := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨hx, l, hl, v, hv⟩ := G.mem_branchSystem_iff.mp hx
    obtain ⟨i, j, rfl⟩ := cover v
    exact ⟨i, (hb i).exists_extend_of_reflectionList_eq_single hx hl hv⟩
  · rintro ⟨i, y, hy, rfl⟩
    exact (hb i).extend_mem_branchSystem hy

/-- Finiteness is local on any cover by blocks. Only one block per vertex is
needed, so the cover itself need not be finite. -/
theorem finite_branchSystem_iff :
    G.branchSystem.Finite ↔ ∀ i, (B i).branchSystem.Finite := by
  constructor
  · intro hg i
    refine hg.of_injOn (fun _ hx => (hb i).extend_mem_branchSystem hx) ?_
    exact (extend_injective (f i).injective (0 : V → ℤ)).injOn
  · intro h
    choose a ha using cover
    have hc : ∀ v, ∃ w, v ∈ Set.range (f (a w)) := fun v => ⟨v, ha v⟩
    rw [branchSystem_eq_iUnion (fun v => hb (a v)) hc]
    exact Set.finite_iUnion fun v => (h (a v)).image _

variable (sep : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))

include sep

/-- A partition of the graph induces the disjoint sum decomposition of its branches. -/
noncomputable def branchSystemEquivSigma (hb : ∀ i, (B i).IsBlock G (f i))
    (cover : ∀ v, ∃ i, v ∈ Set.range (f i))
    (sep : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) :
    G.branchSystem ≃ Σ i, (B i).branchSystem := by
  let t := fun i => (fun x : U i → ℤ => extend (f i) x 0) '' (B i).branchSystem
  have hd : Pairwise (fun i j => Disjoint (t i) (t j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, _, hz⟩
    apply G.ne_zero_of_mem_branchSystem ((hb i).extend_mem_branchSystem hy)
    funext v
    by_cases hv : v ∈ Set.range (f i)
    · have hnot := Set.disjoint_left.mp (sep i j hij) hv
      exact (congrFun hz v).symm.trans (extend_apply' _ _ _ hnot)
    · exact extend_apply' _ _ _ hv
  exact (Set.equivOfEq (branchSystem_eq_iUnion hb cover)).trans
    ((Set.unionEqSigmaOfDisjoint (t := t) hd).trans
      (Equiv.sigmaCongrRight fun i =>
        (Equiv.Set.image _ _ (extend_injective (f i).injective (0 : V → ℤ))).symm))

/-- The inverse assembles a branch by extension by zero. -/
@[simp] theorem branchSystemEquivSigma_symm_apply (y : Σ i, (B i).branchSystem) :
    ((branchSystemEquivSigma hb cover sep).symm y).val = extend (f y.1) y.2.val 0 := by
  rfl

/-- The branch count is additive over a finite partition into finite-type blocks. -/
theorem ncard_branchSystem_eq_sum [Fintype ι] (h : ∀ i, (B i).branchSystem.Finite) :
    G.branchSystem.ncard = ∑ i, (B i).branchSystem.ncard := by
  have : ∀ i, Finite (B i).branchSystem := fun i => (h i).to_subtype
  simpa only [Nat.card_sigma, Nat.card_coe_set_eq] using
    Nat.card_congr (branchSystemEquivSigma hb cover sep)

end Partition

section Small

variable [Fintype V] [DecidableEq V]

/-- A partition into single vertices and two-vertex graphs has finite branch system.
Each single vertex contributes one branch and each pair contributes its label length.
The base sequence counts two isolated vertices. -/
theorem finite_and_ncard_branchSystem_of_rankOne_rankTwo
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → LabeledGraph Unit) (a : ι → Unit ↪ V) (b : κ → Bool ↪ V)
    (s : κ → Bool) {w : κ → List ℕ} (hw : ∀ j, IsDimensionSequence (w j))
    (ha : ∀ i, (A i).IsBlock G (a i))
    (hb : ∀ j, (rankTwo (s j) (hw j)).IsBlock G (b j))
    (cover : ∀ v, (∃ i, v ∈ Set.range (a i)) ∨ ∃ j, v ∈ Set.range (b j))
    (sep : Pairwise (fun i j => Disjoint
      (Sum.elim (fun k => Set.range (a k)) (fun k => Set.range (b k)) i)
      (Sum.elim (fun k => Set.range (a k)) (fun k => Set.range (b k)) j))) :
    G.branchSystem.Finite ∧
      G.branchSystem.ncard = Fintype.card ι + ∑ j, (w j).length := by
  let U : ι ⊕ κ → Type := Sum.elim (fun _ => Unit) (fun _ => Bool)
  let B : ∀ i, LabeledGraph (U i) := Sum.rec A (fun j => rankTwo (s j) (hw j))
  let f : ∀ i, U i ↪ V := Sum.rec a b
  let : ∀ i, Fintype (U i) := Sum.rec (fun _ => (inferInstance : Fintype Unit))
    (fun _ => (inferInstance : Fintype Bool))
  let : ∀ i, DecidableEq (U i) := Sum.rec (fun _ => (inferInstance : DecidableEq Unit))
    (fun _ => (inferInstance : DecidableEq Bool))
  have h : ∀ i, (B i).IsBlock G (f i) := Sum.rec ha hb
  have hc : ∀ v, ∃ i, v ∈ Set.range (f i) := by
    intro v
    rcases cover v with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr j, hj⟩
  have hd : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)) := by
    intro i j hij
    cases i <;> cases j <;> exact sep hij
  have hf : ∀ i, (B i).branchSystem.Finite := by
    rintro (i | j)
    · exact (branchSystem_eq_singleton (A i) ()).symm ▸ Set.finite_singleton _
    · exact finite_branchSystem_rankTwo (s j) (hw j)
  refine ⟨(finite_branchSystem_iff h hc).mpr hf, ?_⟩
  rw [ncard_branchSystem_eq_sum h hc hd hf, Fintype.sum_sum_type]
  have hA (i : ι) : (B (.inl i)).branchSystem.ncard = 1 := by
    exact (branchSystem_eq_singleton (A i) ()).symm ▸ Set.ncard_singleton _
  have hB (j : κ) : (B (.inr j)).branchSystem.ncard = (w j).length :=
    ncard_branchSystem_rankTwo (s j) (hw j)
  simp [hA, hB]

end Small

end TauCeti.DimensionSequence.LabeledGraph
