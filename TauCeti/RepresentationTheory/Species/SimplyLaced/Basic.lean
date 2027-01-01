/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RepresentationTheory.Species.LabeledGraph
public import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter
import TauCeti.RepresentationTheory.Quiver.Reflection.Existence

/-!
# Simply laced branch systems

For the label `[1, 1, 1]` a rotation changes no coefficient. At a sink the labeled
reflection therefore uses exactly the multiplicities in the ordinary quiver reflection.
We compare the actions along a sink-admissible word, keeping track of the orientation
even though the ordinary simple reflections are independent of it.

For a positive definite Tits form this identifies the branches with the positive roots.
The reduction of a positive root must use an admissible word. In the other direction
invariance of the form suffices, without any condition on intermediate signs.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, Theorem 1, p. 237 (simply laced case).
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

universe u v

variable {V : Type u} {G : LabeledGraph V}

/-- The arrows of `q` correspond to the labels `[1, 1, 1]`, with multiplicity one.
Using counts allows the arrow types of `q` and `G.toQuiver` to live in different universes. -/
structure IsSimplyLacedLabeling (G : LabeledGraph V) (q : _root_.Quiver.{v} V)
    [∀ a b : V, Fintype (@_root_.Quiver.Hom V q a b)] : Prop where
  /-- Each ordered pair carries the label for its arrow count. -/
  label (a b : V) :
    (G.label a b = [0, 0] ∧ Fintype.card (@_root_.Quiver.Hom V q a b) = 0) ∨
    (G.label a b = [1, 1, 1] ∧ Fintype.card (@_root_.Quiver.Hom V q a b) = 1)

/-- The label condition on a graph suffices for comparison with its own quiver. -/
theorem isSimplyLacedLabeling_toQuiver
    [∀ a b : V, Fintype (@_root_.Quiver.Hom V G.toQuiver a b)]
    (h : ∀ a b, G.label a b = [0, 0] ∨ G.label a b = [1, 1, 1]) :
    G.IsSimplyLacedLabeling G.toQuiver := by
  constructor
  intro a b
  rcases h a b with hab | hab
  · exact Or.inl ⟨hab, Fintype.card_eq_zero_iff.mpr ((G.isEmpty_hom_iff a b).mpr hab)⟩
  · refine Or.inr ⟨hab, Fintype.card_eq_one_iff.mpr ?_⟩
    rw [hom_toQuiver]
    exact ⟨⟨by simp [hab]⟩, fun _ => Subsingleton.elim _ _⟩

namespace IsSimplyLacedLabeling

variable [q : _root_.Quiver.{v} V] [hq : ∀ a b : V, Fintype (a ⟶ b)]

/-- A sink for the labels is exactly a sink for the given quiver. -/
theorem isSink_iff (h : G.IsSimplyLacedLabeling q) (i : V) :
    @Quiver.IsSink V G.toQuiver i ↔ Quiver.IsSink i := by
  rw [G.isSink_iff, Quiver.isSink_iff]
  refine forall_congr' fun j => ?_
  rw [← Fintype.card_eq_zero_iff]
  rcases h.label i j with ⟨e, c⟩ | ⟨e, c⟩ <;> simp [e, c]

variable [DecidableEq V]

/-- Reflection preserves the labeling, even at a vertex which is not a sink. -/
theorem reflectAt (h : G.IsSimplyLacedLabeling q) (i : V) :
    @IsSimplyLacedLabeling V (G.reflectAt i) (Quiver.reflectAt q i)
      (@Quiver.instFintypeReflectHom V q hq i) := by
  refine @IsSimplyLacedLabeling.mk V (G.reflectAt i) (Quiver.reflectAt q i)
    (@Quiver.instFintypeReflectHom V q hq i) fun a b => ?_
  -- Expose the reflected arrow types for the cardinality lemmas at the two endpoints.
  change _ ∧ Fintype.card (Quiver.reflectHom i a b) = 0 ∨
    _ ∧ Fintype.card (Quiver.reflectHom i a b) = 1
  have rotated (j k : V) :
      ((G.label j k).rotate 1 = [0, 0] ∧ Fintype.card (j ⟶ k) = 0) ∨
      ((G.label j k).rotate 1 = [1, 1, 1] ∧ Fintype.card (j ⟶ k) = 1) := by
    rcases h.label j k with ⟨e, c⟩ | ⟨e, c⟩
    · exact Or.inl ⟨(congrArg (fun s : List ℕ => s.rotate 1) e).trans (by decide), c⟩
    · exact Or.inr ⟨(congrArg (fun s : List ℕ => s.rotate 1) e).trans (by decide), c⟩
  by_cases ha : a = i
  · subst a
    rw [label_reflectAt_left, Quiver.card_reflectHom_left]
    exact rotated b i
  by_cases hb : b = i
  · subst b
    rw [label_reflectAt_right, Quiver.card_reflectHom_right]
    exact rotated i a
  rw [label_reflectAt_of_ne_of_ne _ ha hb, Quiver.card_reflectHom_of_ne_of_ne ha hb]
  exact h.label a b

/-- Reflection along any list preserves a simply laced labeling, even if the list
is not sink-admissible. -/
theorem reflectList (h : G.IsSimplyLacedLabeling q) (l : List V) :
    @IsSimplyLacedLabeling V (G.reflectList l) (Quiver.reflectList q l)
      (Quiver.fintypeHomReflectList l q hq) := by
  induction l generalizing G q with
  | nil => exact h
  | cons i _ ih =>
    exact ih (q := Quiver.reflectAt q i) (hq := @Quiver.instFintypeReflectHom V q hq i)
      (h.reflectAt i)

/-- Reflecting once at each vertex restores a simply laced labeling, since both
allowed labels are constant under rotation. -/
theorem reflectList_eq_self (h : G.IsSimplyLacedLabeling q) {l : List V} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : G.reflectList l = G := by
  ext a b : 3
  let _ := Quiver.fintypeHomReflectList l q hq
  have hc := Fintype.card_congr (Equiv.cast (Quiver.hom_reflectList_of_forall_mem q hnd hall a b))
  have h₁ := (h.reflectList l).label a b
  have h₂ := h.label a b
  grind

omit [DecidableEq V] in
/-- The two orientations admit the same sink words. -/
theorem isSinkAdmissible_iff (h : G.IsSimplyLacedLabeling q) (l : List V) :
    Quiver.IsSinkAdmissible G.toQuiver l ↔ Quiver.IsSinkAdmissible q l := by
  classical
  induction l generalizing G q with
  | nil => simp
  | cons i l ih =>
    rw [Quiver.isSinkAdmissible_cons, Quiver.isSinkAdmissible_cons, h.isSink_iff,
      ← toQuiver_reflectAt, ih (q := Quiver.reflectAt q i)
        (hq := @Quiver.instFintypeReflectHom V q hq i) (h.reflectAt i)]

variable [Fintype V]

/-- At a sink of `q`, the labeled reflection of `G` agrees with the ordinary simple
reflection of `q`. -/
theorem reflection_eq_vertexPreReflection (h : G.IsSimplyLacedLabeling q)
    {i : V} (hi : Quiver.IsSink i) (d : V → ℤ) :
    G.reflection i d = vertexPreReflection V i d := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [reflection_apply_self, vertexPreReflection_apply_self_of_isEmpty V hi.isEmpty_hom_self]
    refine congrArg (-d i + ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [Fintype.card_eq_zero_iff.mpr (hi.isEmpty_hom a)]
    rcases h.label a i with ⟨e, c⟩ | ⟨e, c⟩ <;> simp [e, c]
  rw [reflection_apply_of_ne _ hj, vertexPreReflection_apply_of_ne V i d hj]

/-- A sink-admissible word acts by the ordinary simple reflections of the initial quiver. -/
theorem reflectionList_eq_vertexPreReflectionList (h : G.IsSimplyLacedLabeling q)
    {l : List V} (hl : Quiver.IsSinkAdmissible q l) (d : V → ℤ) :
    G.reflectionList l d = vertexPreReflectionList V l d := by
  induction l generalizing G q d with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := Quiver.isSinkAdmissible_cons.mp hl
    rw [reflectionList_cons, LinearEquiv.trans_apply,
      ih (q := Quiver.reflectAt q i) (hq := @Quiver.instFintypeReflectHom V q hq i)
        (h.reflectAt i) ht,
      vertexPreReflectionList_reflectAt V q hq, h.reflection_eq_vertexPreReflection hi,
      vertexPreReflectionList_apply_cons]

/-- For a positive definite Tits form the branches are precisely the positive roots. -/
theorem branchSystem_eq (h : G.IsSimplyLacedLabeling q) (hpd : (titsForm V).PosDef) :
    G.branchSystem = {d : V → ℤ | 0 ≤ d ∧ titsForm V d = 1} := by
  ext d
  rw [mem_branchSystem_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hd => ⟨?_, ?_⟩
  · rintro ⟨l, hl, j, hj⟩
    have ha := (h.isSinkAdmissible_iff l).mp hl
    rw [h.reflectionList_eq_vertexPreReflectionList ha] at hj
    rw [← titsForm_vertexPreReflectionList V (l := l) (fun _ hi => ha.isEmpty_hom_self hi) d,
      hj, titsForm_single_of_isEmpty V (isEmpty_hom_self_of_titsForm_posDef V hpd j)]
  · intro hroot
    obtain ⟨l, j, hl, hj, -⟩ :=
      exists_isSinkAdmissible_vertexPreReflectionList_eq_single_and_nonneg V hpd hd hroot
    exact ⟨l, (h.isSinkAdmissible_iff l).mpr hl, j,
      (h.reflectionList_eq_vertexPreReflectionList hl d).trans hj⟩

/-- Finiteness of the simply laced branch system in positive definite type. -/
theorem finite_branchSystem (h : G.IsSimplyLacedLabeling q) (hpd : (titsForm V).PosDef) :
    G.branchSystem.Finite := by
  rw [h.branchSystem_eq hpd]
  exact finite_setOf_nonneg_titsForm_eq_one V hpd

/-- For a positive definite Tits form, the number of branches equals the number of
positive roots, the nonnegative integral vectors of Tits norm one. -/
theorem ncard_branchSystem (h : G.IsSimplyLacedLabeling q) (hpd : (titsForm V).PosDef) :
    G.branchSystem.ncard = Nat.card {d : V → ℤ // 0 ≤ d ∧ titsForm V d = 1} := by
  rw [h.branchSystem_eq hpd, ← Nat.card_coe_set_eq, Set.coe_ofPred]

end IsSimplyLacedLabeling

end TauCeti.DimensionSequence.LabeledGraph
