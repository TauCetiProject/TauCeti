/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible
public import TauCeti.RepresentationTheory.Species.DimensionSequence

/-!
# Reflections of graphs labeled by dimension sequences

An ordered pair of vertices carries a dimension sequence. The label `[0, 0]` means that
there is no arrow. We store labels in the order of the rank-two branch recurrence,
so a sink reflection uses the head coefficient and moves it to the end. In the reversed
order of Dowbor–Ringel–Simson this moves the last coefficient to the front.

The underlying quiver determines which lists of vertices are sink-admissible. The linear
maps along such a list use the **current** labels, which can change even when the underlying
quiver returns to its original orientation. The branch system consists of the nonnegative
integral vectors taken to a coordinate vector by one of these composites. The linear
action commutes with additive maps on coordinates, so negation on the integral coordinate vectors
implies negation on every vector over any commutative ring.

The graph and linear operations support computation on concrete finite examples,
including reduction of the successive labels and coordinates by `decide`.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §§2–3, pp. 236–237.
-/

public section

namespace TauCeti.DimensionSequence

/-- An oriented graph with dimension-sequence labels. The two orientations of a pair
are independent. The graph operations and admissibility predicates work on arbitrary
vertex sets. The decision procedures for sink and source admissibility and the vector
action require `[Fintype V]`. -/
@[ext]
structure LabeledGraph (V : Type*) where
  /-- Label of the arrow from `i` to `j`, or `[0, 0]` if absent. -/
  label (i j : V) : List ℕ
  /-- Every label satisfies the rank-two insertion rule. -/
  isDimensionSequence (i j : V) : IsDimensionSequence (label i j)

namespace LabeledGraph

variable {V : Type*} (G : LabeledGraph V)

/-- Forget the labels, retaining one arrow for each nontrivial sequence. -/
@[instance_reducible] def toQuiver : _root_.Quiver.{0} V :=
  ⟨fun i j => PLift (G.label i j ≠ [0, 0])⟩

/-- The arrow type records precisely that the ordered label is nontrivial. -/
theorem hom_toQuiver (i j : V) :
    @_root_.Quiver.Hom V G.toQuiver i j = PLift (G.label i j ≠ [0, 0]) := (rfl)

/-- Absence of an arrow is detected by the base sequence. -/
@[simp] theorem isEmpty_hom_iff (i j : V) :
    IsEmpty (@_root_.Quiver.Hom V G.toQuiver i j) ↔ G.label i j = [0, 0] := by
  simp [hom_toQuiver, ← not_nonempty_iff]

/-- A sink has only trivial outgoing labels. -/
theorem isSink_iff (i : V) :
    @Quiver.IsSink V G.toQuiver i ↔ ∀ j, G.label i j = [0, 0] := by
  simp only [Quiver.isSink_iff, isEmpty_hom_iff]

/-- A source has only trivial incoming labels. -/
theorem isSource_iff (i : V) :
    @Quiver.IsSource V G.toQuiver i ↔ ∀ j, G.label j i = [0, 0] := by
  simp only [Quiver.isSource_iff, isEmpty_hom_iff]

/-- Opposite orientation with reversed reading order. This turns source reflections
into sink reflections. -/
@[expose] def op : LabeledGraph V where
  label i j := (G.label j i).reverse
  isDimensionSequence i j := (G.isDimensionSequence j i).reverse

@[simp] theorem label_op (i j : V) : G.op.label i j = (G.label j i).reverse := (rfl)

@[simp] theorem op_op : G.op.op = G := by
  ext i j : 3
  simp

variable [DecidableEq V]

/-- Reverse all incident arrows and advance their labels by one coefficient. At a sink
only the incoming arrows can have nontrivial labels. -/
@[expose] def reflectAt (i : V) : LabeledGraph V where
  label j k := if j = i ∨ k = i then (G.label k j).rotate 1 else G.label j k
  isDimensionSequence j k := by
    split
    · exact (G.isDimensionSequence k j).rotate 1
    · exact G.isDimensionSequence j k

@[simp] theorem label_reflectAt_left (i j : V) :
    (G.reflectAt i).label i j = (G.label j i).rotate 1 := by
  simp [reflectAt]

@[simp] theorem label_reflectAt_right (i j : V) :
    (G.reflectAt i).label j i = (G.label i j).rotate 1 := by
  simp [reflectAt]

@[simp] theorem label_reflectAt_of_ne_of_ne {i j k : V} (hj : j ≠ i) (hk : k ≠ i) :
    (G.reflectAt i).label j k = G.label j k := by
  simp [reflectAt, hj, hk]

/-- In the ordering of Dowbor–Ringel–Simson, sink reflection takes the final entry
of the old incoming label to the front of the new outgoing label. -/
theorem reverse_label_reflectAt {i j : V} {s : List ℕ} {a : ℕ}
    (h : (G.label j i).reverse = s ++ [a]) :
    ((G.reflectAt i).label i j).reverse = a :: s := by
  rw [label_reflectAt_left, List.reverse_eq_iff.mp h]
  simp [List.reverse_cons]

/-- Forgetting the labels intertwines labeled and ordinary quiver reflection. -/
@[simp] theorem toQuiver_reflectAt (i : V) :
    (G.reflectAt i).toQuiver = Quiver.reflectAt G.toQuiver i := by
  let _ := G.toQuiver
  suffices h : ∀ j k, @_root_.Quiver.Hom V (G.reflectAt i).toQuiver j k =
      @_root_.Quiver.Hom V (Quiver.reflectAt G.toQuiver i) j k from
    congrArg _root_.Quiver.mk (funext fun j => funext (h j))
  intro j k
  have h (l : List ℕ) : l.rotate 1 = [0, 0] ↔ l = [0, 0] := List.rotate_eq_iff
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [hj, hk, hom_toQuiver, ne_eq, h]

/-- Source reflection reverses the incident arrows and rotates their labels backwards. -/
@[expose] def unreflectAt (i : V) : LabeledGraph V := (G.op.reflectAt i).op

theorem unreflectAt_def (i : V) : G.unreflectAt i = (G.op.reflectAt i).op := (rfl)

@[simp] theorem label_unreflectAt_left (i j : V) :
    (G.unreflectAt i).label i j = ((G.label j i).reverse.rotate 1).reverse := by
  simp [unreflectAt_def]

@[simp] theorem label_unreflectAt_right (i j : V) :
    (G.unreflectAt i).label j i = ((G.label i j).reverse.rotate 1).reverse := by
  simp [unreflectAt_def]

@[simp] theorem label_unreflectAt_of_ne_of_ne {i j k : V} (hj : j ≠ i) (hk : k ≠ i) :
    (G.unreflectAt i).label j k = G.label j k := by
  simp [unreflectAt_def, hj, hk]

@[simp] theorem unreflectAt_reflectAt (i : V) :
    (G.reflectAt i).unreflectAt i = G := by
  ext j k : 3
  have h (l : List ℕ) : (((l.rotate 1).reverse).rotate 1).reverse = l := by
    rw [List.reverse_eq_iff, List.rotate_eq_iff, List.reverse_rotate, List.length_reverse]
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [unreflectAt_def, hj, hk, h]

@[simp] theorem reflectAt_unreflectAt (i : V) :
    (G.unreflectAt i).reflectAt i = G := by
  simpa only [unreflectAt_def, op_op] using congrArg op (G.op.unreflectAt_reflectAt i)

/-- Labeled graph after reflecting at the successive vertices, starting at the head. -/
@[expose] def reflectList (l : List V) : LabeledGraph V := l.foldl (·.reflectAt ·) G

@[simp] theorem reflectList_nil : G.reflectList [] = G := (rfl)

@[simp] theorem reflectList_cons (i : V) (l : List V) :
    G.reflectList (i :: l) = (G.reflectAt i).reflectList l := (rfl)

theorem reflectList_append (l m : List V) :
    G.reflectList (l ++ m) = (G.reflectList l).reflectList m :=
  List.foldl_append

/-- For distinct endpoints a repetition-free list reverses an arrow if exactly one
endpoint occurs, rotating its label once for each endpoint on the list. -/
theorem label_reflectList_of_nodup {l : List V} (hl : l.Nodup) {i j : V} (hij : i ≠ j) :
    (G.reflectList l).label i j =
      if i ∈ l then
        if j ∈ l then (G.label i j).rotate 2 else (G.label j i).rotate 1
      else if j ∈ l then (G.label j i).rotate 1 else G.label i j := by
  induction l generalizing G with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hk, hnd⟩ := List.nodup_cons.mp hl
    rw [reflectList_cons, ih _ hnd]
    by_cases hi : i = k
    · subst k
      by_cases hj : j ∈ l <;> simp [hk, hj, hij.symm]
    by_cases hj : j = k
    · subst k
      by_cases h : i ∈ l <;> simp [hk, h, hij]
    · simp [hi, hj]

/-- Each pass through a repetition-free list containing both distinct endpoints
restores the arrow direction and advances the label by two places. -/
theorem label_reflectList_flatten_replicate {l : List V} (hl : l.Nodup) {i j : V}
    (hij : i ≠ j) (hi : i ∈ l) (hj : j ∈ l) (n : ℕ) :
    (G.reflectList (List.replicate n l).flatten).label i j = (G.label i j).rotate (2 * n) := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, reflectList_append, ih,
      label_reflectList_of_nodup _ hl hij, ite_eq_left hi, ite_eq_left hj, List.rotate_rotate,
      Nat.mul_succ, Nat.add_comm]

@[simp] theorem toQuiver_reflectList (l : List V) :
    (G.reflectList l).toQuiver = Quiver.reflectList G.toQuiver l :=
  (List.foldl_hom toQuiver (fun G i ↦ (G.toQuiver_reflectAt i).symm)).symm

/-- Admissibility checks the labels after each prefix: at the next vertex all outgoing
labels must be trivial. -/
theorem isSinkAdmissible_iff (l : List V) :
    Quiver.IsSinkAdmissible G.toQuiver l ↔
      ∀ s t : List V, ∀ i : V, l = s ++ i :: t →
        ∀ j, (G.reflectList s).label i j = [0, 0] := by
  rw [Quiver.isSinkAdmissible_def]
  refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun i => ?_
  rw [← toQuiver_reflectList, isSink_iff]

/-- Test admissibility by reading the current labels at successive vertices. -/
instance decidableIsSinkAdmissible [Fintype V] (G : LabeledGraph V) :
    (l : List V) → Decidable (Quiver.IsSinkAdmissible G.toQuiver l)
  | [] => isTrue (Quiver.isSinkAdmissible_nil _)
  | i :: l =>
    letI := (G.reflectAt i).decidableIsSinkAdmissible l
    decidable_of_iff ((∀ j, G.label i j = [0, 0]) ∧
        Quiver.IsSinkAdmissible (G.reflectAt i).toQuiver l)
      (by rw [Quiver.isSinkAdmissible_cons, G.isSink_iff, toQuiver_reflectAt])

/-- Undo the graph changes by taking the opposite graph and reflecting in reverse order. -/
@[simp] theorem reflectList_reverse_op_reflectList (l : List V) :
    (G.reflectList l).op.reflectList l.reverse = G.op := by
  induction l generalizing G with
  | nil => simp
  | cons i l ih =>
    simp only [reflectList_cons, List.reverse_cons, reflectList_append, ih, reflectList_nil]
    simpa only [unreflectAt_def, op_op] using congrArg op (G.unreflectAt_reflectAt i)

@[simp] theorem toQuiver_unreflectAt (i : V) :
    (G.unreflectAt i).toQuiver = Quiver.reflectAt G.toQuiver i := by
  rw [← Quiver.reflectAt_reflectAt (G.unreflectAt i).toQuiver i,
    ← toQuiver_reflectAt, reflectAt_unreflectAt]

omit [DecidableEq V] in
/-- A list of sources is a list of sinks in the opposite graph, in the same order. -/
@[simp] theorem isSinkAdmissible_op_iff (l : List V) :
    Quiver.IsSinkAdmissible G.op.toQuiver l ↔ Quiver.IsSourceAdmissible G.toQuiver l := by
  classical
  induction l generalizing G with
  | nil => simp
  | cons i l ih =>
    rw [Quiver.isSinkAdmissible_cons, Quiver.isSourceAdmissible_cons, isSink_iff, isSource_iff,
      ← toQuiver_reflectAt, ← toQuiver_unreflectAt, ← ih (G.unreflectAt i), unreflectAt_def, op_op]
    simp [List.reverse_eq_iff]

/-- Test source admissibility by testing sinks in the opposite graph. -/
instance decidableIsSourceAdmissible [Fintype V] (l : List V) :
    Decidable (Quiver.IsSourceAdmissible G.toQuiver l) :=
  decidable_of_iff _ (G.isSinkAdmissible_op_iff l)

/-! ## The linear action -/

variable [Fintype V] {R : Type*} [CommRing R]

/-- The linear form at `i` returns twice the `i`-th coordinate
minus the weighted contributions from the other vertices. -/
@[expose] def coroot (i : V) : Module.Dual R (V → R) :=
  (2 : R) • LinearMap.proj i -
    ∑ j ∈ Finset.univ.erase i, ((G.label j i).headD 0 : R) • LinearMap.proj j

theorem coroot_apply (i : V) (x : V → R) :
    G.coroot i x = 2 * x i -
      ∑ j ∈ Finset.univ.erase i, ((G.label j i).headD 0 : R) * x j := by
  simp [coroot, LinearMap.sum_apply]

@[simp] theorem coroot_single (i : V) : G.coroot i (Pi.single i (1 : R)) = 2 := by
  rw [coroot_apply, Pi.single_eq_same, mul_one, sub_eq_self]
  exact Finset.sum_eq_zero fun j hj => by
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, mul_zero]

/-- The linear reflection for the current labels, used at a sink. At an arbitrary
vertex we use just the incoming labels from other vertices, ignoring loops. -/
@[expose] def reflection (i : V) : (V → R) ≃ₗ[R] (V → R) :=
  Module.reflection (G.coroot_single i)

/-- With its labels held fixed, each individual reflection is an involution. -/
@[simp] theorem reflection_symm (i : V) :
    (G.reflection (R := R) i).symm = G.reflection i :=
  Module.reflection_symm _

@[simp] theorem reflection_reflection (i : V) (x : V → R) :
    G.reflection i (G.reflection i x) = x :=
  Module.involutive_reflection (G.coroot_single i) x

@[simp] theorem reflection_apply_of_ne {i j : V} (hj : j ≠ i) (x : V → R) :
    G.reflection i x j = x j := by
  simp [reflection, Module.reflection_apply, Pi.single_eq_of_ne hj]

/-- The incoming coefficients are the first entries in the stored order. -/
theorem reflection_apply_self (i : V) (x : V → R) :
    G.reflection i x i = -x i +
      ∑ j ∈ Finset.univ.erase i, ((G.label j i).headD 0 : R) * x j := by
  simp only [reflection, Module.reflection_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, coroot_apply]
  ring

/-- Source reflection uses the last entries of the outgoing labels. -/
theorem op_reflection_apply_self (i : V) (x : V → R) :
    G.op.reflection i x i = -x i +
      ∑ j ∈ Finset.univ.erase i, ((G.label i j).getLastD 0 : R) * x j := by
  simp only [reflection_apply_self, label_op, List.headD_eq_head?, List.head?_reverse,
    List.getLastD_eq_getLast?]

/-- Source reflection on the new labels is inverse to the original sink reflection. -/
@[simp] theorem op_reflection_reflectAt (i : V) :
    (G.reflectAt i).op.reflection (R := R) i = (G.reflection i).symm := by
  rw [reflection_symm]
  ext x j
  by_cases hj : j = i
  · subst j
    rw [op_reflection_apply_self, reflection_apply_self]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [label_reflectAt_left]
    cases G.label k i <;> simp [List.getLastD_eq_getLast?]
  · rw [reflection_apply_of_ne _ hj, reflection_apply_of_ne _ hj]

/-- Compose the vector actions from left to right along a list, updating the labeled
graph at each step before computing the next linear reflection. -/
@[expose] def reflectionList (G : LabeledGraph V) : List V → (V → R) ≃ₗ[R] (V → R)
  | [] => LinearEquiv.refl R _
  | i :: l => (G.reflection i).trans ((G.reflectAt i).reflectionList l)

@[simp] theorem reflectionList_nil :
    G.reflectionList (R := R) [] = LinearEquiv.refl R _ := (rfl)

@[simp] theorem reflectionList_cons (i : V) (l : List V) :
    G.reflectionList (R := R) (i :: l) =
      (G.reflection i).trans ((G.reflectAt i).reflectionList l) := (rfl)

theorem reflectionList_append (l m : List V) :
    G.reflectionList (R := R) (l ++ m) =
      (G.reflectionList l).trans ((G.reflectList l).reflectionList m) := by
  induction l generalizing G with
  | nil => simp
  | cons i l ih =>
    ext x : 1
    simp only [List.cons_append, reflectionList_cons, ih, reflectList_cons,
      LinearEquiv.trans_apply]

section Scalars

variable {S : Type*} [CommRing S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]

/-- An additive map applied to the coordinates commutes with a labeled reflection. -/
theorem reflection_comp (f : F) (i : V) (x : V → R) :
    G.reflection i (f ∘ x) = f ∘ G.reflection i x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [reflection_apply_self, Function.comp_apply, map_add, map_neg, map_sum,
      ← nsmul_eq_mul, map_nsmul]
  · simp [hj]

/-- Applying an additive map coordinatewise commutes with a sequence of reflections. -/
theorem reflectionList_comp (f : F) (l : List V) (x : V → R) :
    G.reflectionList l (f ∘ x) = f ∘ G.reflectionList l x := by
  induction l generalizing G x with
  | nil => simp
  | cons i l ih => simp only [reflectionList_cons, LinearEquiv.trans_apply, reflection_comp, ih]

/-- Negating the integral simple vectors suffices to negate every vector over
every commutative ring. -/
theorem reflectionList_eq_neg_of_single {l : List V}
    (h : ∀ i, G.reflectionList l (Pi.single i (1 : ℤ)) = -(Pi.single i 1)) (x : V → R) :
    G.reflectionList l x = -x := by
  have he : (G.reflectionList (R := R) l).toLinearMap = -LinearMap.id := by
    refine (Pi.basisFun R V).ext fun i => ?_
    have hs : (Int.castRingHom R) ∘ (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
      funext j
      by_cases hji : j = i <;> simp [hji]
    have hi := G.reflectionList_comp (Int.castRingHom R) l (Pi.single i 1)
    rw [hs, h] at hi
    simp only [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply,
      LinearMap.id_apply]
    rw [hi, ← hs]
    funext j
    simp
  exact LinearMap.congr_fun he x

end Scalars

/-- Reverse the entire linear action using the terminal labels and source reflections. -/
theorem reflectionList_symm (l : List V) :
    (G.reflectionList (R := R) l).symm = (G.reflectList l).op.reflectionList l.reverse := by
  induction l generalizing G with
  | nil => simp
  | cons i l ih =>
    simp only [reflectList_cons, List.reverse_cons, reflectionList_append,
      reflectList_reverse_op_reflectList, reflectionList_cons, reflectionList_nil,
      LinearEquiv.trans_refl, op_reflection_reflectAt, LinearEquiv.trans_symm, ih]

/-! ## Branch systems -/

/-- Nonnegative integral vectors carried to a simple vector by a sink-admissible list.
There is no sign condition on intermediate vectors. In the terminology of
Dowbor–Ringel–Simson, these are the preprojective vectors, forming the branch system
when their set is finite. -/
def branchSystem : Set (V → ℤ) :=
  {x | 0 ≤ x ∧ ∃ l : List V, Quiver.IsSinkAdmissible G.toQuiver l ∧
    ∃ i, G.reflectionList l x = Pi.single i 1}

/-- A branch is nonnegative and admits a witness ending at a simple vector. -/
theorem mem_branchSystem_iff {x : V → ℤ} :
    x ∈ G.branchSystem ↔ 0 ≤ x ∧ ∃ l : List V, Quiver.IsSinkAdmissible G.toQuiver l ∧
      ∃ i, G.reflectionList l x = Pi.single i 1 := (Iff.rfl)

/-- Every simple vector is a branch via the empty list. -/
@[simp] theorem single_mem_branchSystem (i : V) : Pi.single i 1 ∈ G.branchSystem :=
  G.mem_branchSystem_iff.mpr
    ⟨Pi.single_nonneg.mpr zero_le_one, [], Quiver.isSinkAdmissible_nil _, i, by simp⟩

/-- On one vertex the only branch is the simple vector, even in the presence of a loop. -/
theorem branchSystem_eq_singleton [Subsingleton V] (v : V) :
    G.branchSystem = {Pi.single v 1} := by
  have ha (l : List V) (x : V → ℤ) : |G.reflectionList l x v| = |x v| := by
    induction l generalizing G x with
    | nil => rfl
    | cons i l ih =>
      have he : Finset.univ.erase v = ∅ := by
        ext j
        simp [Subsingleton.elim j v]
      rw [Subsingleton.elim i v, reflectionList_cons, LinearEquiv.trans_apply, ih,
        reflection_apply_self, he, Finset.sum_empty, add_zero, abs_neg]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨G.single_mem_branchSystem v, ?_⟩
  intro x hx
  obtain ⟨hn, l, _, i, hi⟩ := G.mem_branchSystem_iff.mp hx
  funext j
  have hv := ha l x
  rw [hi, Subsingleton.elim i v, Pi.single_eq_same, abs_one, abs_of_nonneg (hn v)] at hv
  rw [Subsingleton.elim j v, Pi.single_eq_same, hv]

/-- A branch is nonzero, since all reflections are linear automorphisms. -/
theorem ne_zero_of_mem_branchSystem {x : V → ℤ} (hx : x ∈ G.branchSystem) : x ≠ 0 := by
  obtain ⟨_, l, _, i, hi⟩ := G.mem_branchSystem_iff.mp hx
  rw [← (G.reflectionList l).map_ne_zero_iff, hi]
  simp

/-- Reconstruct a branch by starting at a simple vector on the terminal graph and
reflecting at sources in reverse order. -/
theorem mem_branchSystem_iff_source {x : V → ℤ} :
    x ∈ G.branchSystem ↔ 0 ≤ x ∧ ∃ l : List V,
      Quiver.IsSourceAdmissible (G.reflectList l).toQuiver l.reverse ∧
      ∃ i, x = (G.reflectList l).op.reflectionList l.reverse (Pi.single i 1) := by
  simp only [mem_branchSystem_iff, toQuiver_reflectList, ← reflectionList_symm,
    LinearEquiv.eq_symm_apply]
  refine and_congr_right fun _ => exists_congr fun l => and_congr_left fun _ => ?_
  exact ⟨fun h => h.isSourceAdmissible_reverse, fun h => by
    simpa only [Quiver.reflectList_reverse_reflectList, List.reverse_reverse] using
      h.isSinkAdmissible_reverse⟩

end LabeledGraph

end TauCeti.DimensionSequence
