/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Acyclic.TopologicalSort
public import TauCeti.RepresentationTheory.Quiver.Reflection.Iterate

/-!
# Sink- and source-admissible lists of vertices of a quiver

Reflecting a quiver at a sink reverses the arrows meeting that vertex. Composing several such
reflections calls for a list of vertices that is *sink-admissible*: each entry must be a sink of
the quiver obtained by reflecting at all the entries preceding it, the iterated reflection
`TauCeti.Quiver.reflectList` of
`TauCeti.RepresentationTheory.Quiver.Reflection.Iterate`. This file constructs such an ordering
for every finite acyclic quiver.

Dually, a list is *source-admissible* when each entry is a source after reflecting at its
predecessors. Reversing an admissible list gives a list admissible for the opposite kind of vertex
in the quiver obtained after all the reflections.

## Main definitions

* `TauCeti.Quiver.IsSinkAdmissible`: a list of vertices each of which is a sink of the quiver
  reflected at its predecessors.
* `TauCeti.Quiver.IsSourceAdmissible`: a list of vertices each of which is a source of the quiver
  reflected at its predecessors.

## Main results

* `TauCeti.Quiver.IsAcyclic.exists_isSinkAdmissible`: a finite acyclic quiver has a
  repetition-free sink-admissible ordering of all of its vertices.
* `TauCeti.Quiver.isSinkAdmissible_of_pairwise`: a repetition-free list along which no arrow runs
  forwards, whose entries carry no loop and emit no arrow off the list, is sink-admissible, with
  `TauCeti.Quiver.isSinkAdmissible_of_pairwise_of_forall_mem` the case of a list of all the
  vertices, where the last hypothesis — that no arrow leaves the list — is automatic.
* `TauCeti.Quiver.IsSinkAdmissible.isEmpty_hom_self`: no vertex of a sink-admissible list carries
  a loop.
* `TauCeti.Quiver.IsSinkAdmissible.isSourceAdmissible_reverse` and
  `TauCeti.Quiver.IsSourceAdmissible.isSinkAdmissible_reverse`: reversing an admissible list gives a
  list admissible for the opposite kind of vertex in the fully reflected quiver.

## References

Admissible orderings are the input the Coxeter functor is assembled from. See
Bernstein--Gelfand--Ponomarev, *Coxeter functors and Gabriel's theorem*, and
Assem--Simson--Skowroński, *Elements of the Representation Theory of Associative Algebras* I, VII.5.
-/

public section

namespace TauCeti

open _root_.Quiver

universe u v

variable {V : Type u}

namespace Quiver

private def IsAdmissibleWith
    (P : (q : _root_.Quiver.{v} V) → V → Prop) (q : _root_.Quiver.{v} V) (l : List V) : Prop :=
  ∀ t u : List V, ∀ i : V, l = t ++ i :: u → P (reflectList q t) i

private theorem isAdmissibleWith_nil
    (P : (q : _root_.Quiver.{v} V) → V → Prop) (q : _root_.Quiver.{v} V) :
    IsAdmissibleWith P q [] := by
  intro t u i h
  simp at h

private theorem isAdmissibleWith_cons
    (P : (q : _root_.Quiver.{v} V) → V → Prop) {q : _root_.Quiver.{v} V}
    {i : V} {l : List V} :
    IsAdmissibleWith P q (i :: l) ↔
      P q i ∧ IsAdmissibleWith P (reflectAt q i) l := by
  constructor
  · intro h
    refine ⟨?_, fun t u j ht ↦ ?_⟩
    · have := h [] l i rfl
      rwa [reflectList_nil] at this
    · have := h (i :: t) u j (by rw [List.cons_append, ht])
      rwa [reflectList_cons] at this
  · rintro ⟨hi, h⟩ t u j hj
    rcases t with _ | ⟨a, t⟩
    · rw [List.nil_append, List.cons.injEq] at hj
      rw [reflectList_nil, ← hj.1]
      exact hi
    · rw [List.cons_append, List.cons.injEq] at hj
      rw [← hj.1, reflectList_cons]
      exact h t u j hj.2

private theorem isAdmissibleWith_append
    (P : (q : _root_.Quiver.{v} V) → V → Prop) {q : _root_.Quiver.{v} V}
    {l₁ l₂ : List V} :
    IsAdmissibleWith P q (l₁ ++ l₂) ↔
      IsAdmissibleWith P q l₁ ∧ IsAdmissibleWith P (reflectList q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil =>
      rw [List.nil_append, reflectList_nil]
      exact (and_iff_right (isAdmissibleWith_nil P q)).symm
  | cons i l₁ ih =>
      rw [List.cons_append, isAdmissibleWith_cons, isAdmissibleWith_cons,
        reflectList_cons, ih, and_assoc]

private theorem isAdmissibleWith_flatten_replicate
    (P : (q : _root_.Quiver.{v} V) → V → Prop) {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsAdmissibleWith P q l) (h : reflectList q l = q) (n : ℕ) :
    IsAdmissibleWith P q (List.replicate n l).flatten := by
  induction n with
  | zero => exact isAdmissibleWith_nil P q
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, isAdmissibleWith_append, h]
    exact ⟨hl, ih⟩

/-! ### Sink-admissible lists -/

/-- A list of vertices is **sink-admissible** for the quiver structure `q` when each of its
entries is a sink of the quiver obtained by reflecting `q` at all the entries preceding it. This
is the hypothesis under which the reflection functors at the successive entries can be composed at
all; the composite is the Coxeter functor when the list is in addition repetition-free and
contains every vertex, in which case the reflections carry `q` back to itself by
`TauCeti.Quiver.reflectList_eq_self`. -/
def IsSinkAdmissible (q : _root_.Quiver.{v} V) (l : List V) : Prop :=
  IsAdmissibleWith (fun q i ↦ @IsSink V q i) q l

/-- The defining condition for a sink-admissible list. -/
theorem isSinkAdmissible_def (q : _root_.Quiver.{v} V) (l : List V) :
    IsSinkAdmissible q l ↔ ∀ t u : List V, ∀ i : V, l = t ++ i :: u →
      @IsSink V (reflectList q t) i :=
  (Iff.rfl)

@[simp]
theorem isSinkAdmissible_nil (q : _root_.Quiver.{v} V) : IsSinkAdmissible q [] := by
  exact isAdmissibleWith_nil _ q

/-- A list is sink-admissible exactly when its head is a sink and its tail is sink-admissible for
the quiver reflected at that head. -/
@[simp]
theorem isSinkAdmissible_cons {q : _root_.Quiver.{v} V} {i : V} {l : List V} :
    IsSinkAdmissible q (i :: l) ↔ @IsSink V q i ∧ IsSinkAdmissible (reflectAt q i) l := by
  exact isAdmissibleWith_cons _

/-- A concatenation is sink-admissible exactly when its first segment is sink-admissible and its
second segment is sink-admissible after reflecting along the first. -/
@[simp]
theorem isSinkAdmissible_append {q : _root_.Quiver.{v} V} {l₁ l₂ : List V} :
    IsSinkAdmissible q (l₁ ++ l₂) ↔
      IsSinkAdmissible q l₁ ∧ IsSinkAdmissible (reflectList q l₁) l₂ := by
  exact isAdmissibleWith_append _

/-- A sink-admissible list that restores the quiver can be repeated arbitrarily often. -/
theorem IsSinkAdmissible.flatten_replicate {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsSinkAdmissible q l) (h : reflectList q l = q) (n : ℕ) :
    IsSinkAdmissible q (List.replicate n l).flatten :=
  isAdmissibleWith_flatten_replicate (fun q i ↦ @IsSink V q i) hl h n

/-- Appending a final sink to a sink-admissible list preserves sink-admissibility. -/
theorem IsSinkAdmissible.append_singleton {q : _root_.Quiver.{v} V} {l : List V} {i : V}
    (hl : IsSinkAdmissible q l) (hi : @IsSink V (reflectList q l) i) :
    IsSinkAdmissible q (l ++ [i]) := by
  exact isSinkAdmissible_append.mpr
    ⟨hl, isSinkAdmissible_cons.mpr ⟨hi, isSinkAdmissible_nil _⟩⟩

/-! ### Source-admissible lists -/

/-- A list of vertices is **source-admissible** when each entry is a source in the quiver obtained
by reflecting at all preceding entries. -/
def IsSourceAdmissible (q : _root_.Quiver.{v} V) (l : List V) : Prop :=
  IsAdmissibleWith (fun q i ↦ @IsSource V q i) q l

/-- The defining condition for a source-admissible list. -/
theorem isSourceAdmissible_def (q : _root_.Quiver.{v} V) (l : List V) :
    IsSourceAdmissible q l ↔
      ∀ t u : List V, ∀ i : V, l = t ++ i :: u → @IsSource V (reflectList q t) i :=
  (Iff.rfl)

@[simp]
theorem isSourceAdmissible_nil (q : _root_.Quiver.{v} V) : IsSourceAdmissible q [] := by
  exact isAdmissibleWith_nil _ q

/-- A list is source-admissible exactly when its head is a source and its tail is
source-admissible after reflecting at the head. -/
@[simp]
theorem isSourceAdmissible_cons {q : _root_.Quiver.{v} V} {i : V} {l : List V} :
    IsSourceAdmissible q (i :: l) ↔
      @IsSource V q i ∧ IsSourceAdmissible (reflectAt q i) l := by
  exact isAdmissibleWith_cons _

/-- A concatenation is source-admissible exactly when its first segment is source-admissible and
its second segment is source-admissible after reflecting along the first. -/
@[simp]
theorem isSourceAdmissible_append {q : _root_.Quiver.{v} V} {l₁ l₂ : List V} :
    IsSourceAdmissible q (l₁ ++ l₂) ↔
      IsSourceAdmissible q l₁ ∧ IsSourceAdmissible (reflectList q l₁) l₂ := by
  exact isAdmissibleWith_append _

/-- A source-admissible list that restores the quiver can be repeated arbitrarily often. -/
theorem IsSourceAdmissible.flatten_replicate {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsSourceAdmissible q l) (h : reflectList q l = q) (n : ℕ) :
    IsSourceAdmissible q (List.replicate n l).flatten :=
  isAdmissibleWith_flatten_replicate (fun q i ↦ @IsSource V q i) hl h n

/-- Appending a final source to a source-admissible list preserves source-admissibility. -/
theorem IsSourceAdmissible.append_singleton {q : _root_.Quiver.{v} V} {l : List V} {i : V}
    (hl : IsSourceAdmissible q l) (hi : @IsSource V (reflectList q l) i) :
    IsSourceAdmissible q (l ++ [i]) := by
  exact isSourceAdmissible_append.mpr
    ⟨hl, isSourceAdmissible_cons.mpr ⟨hi, isSourceAdmissible_nil _⟩⟩

/-- **A reversed sink-admissible list is source-admissible.** After all sink reflections have
been performed, undoing them in reverse order always reflects at a source. -/
theorem IsSinkAdmissible.isSourceAdmissible_reverse {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsSinkAdmissible q l) : IsSourceAdmissible (reflectList q l) l.reverse := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
      obtain ⟨hi, hl⟩ := isSinkAdmissible_cons.mp hl
      rw [reflectList_cons, List.reverse_cons]
      refine (ih hl).append_singleton ?_
      rw [reflectList_reverse_reflectList]
      exact hi.isSource_reflectAt

/-- **A reversed source-admissible list is sink-admissible.** After all source reflections have
been performed, undoing them in reverse order always reflects at a sink. -/
theorem IsSourceAdmissible.isSinkAdmissible_reverse {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsSourceAdmissible q l) : IsSinkAdmissible (reflectList q l) l.reverse := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
      obtain ⟨hi, hl⟩ := isSourceAdmissible_cons.mp hl
      rw [reflectList_cons, List.reverse_cons]
      refine (ih hl).append_singleton ?_
      rw [reflectList_reverse_reflectList]
      exact hi.isSink_reflectAt

/-! ### Recognising a sink-admissible ordering -/

/-- The induction behind `TauCeti.Quiver.isSinkAdmissible_of_pairwise`. The last hypothesis, that
no arrow leaves the list, is what survives the passage from a list to its tail: reflecting at the
head turns the arrows out of the head into arrows into it. -/
private theorem isSinkAdmissible_of_pairwise_aux :
    ∀ (l : List V) (q : _root_.Quiver.{v} V), l.Nodup →
      (∀ x ∈ l, IsEmpty (@_root_.Quiver.Hom V q x x)) →
      (l.Pairwise fun x y ↦ IsEmpty (@_root_.Quiver.Hom V q x y)) →
      (∀ x ∈ l, ∀ b : V, b ∉ l → IsEmpty (@_root_.Quiver.Hom V q x b)) →
      IsSinkAdmissible q l := by
  intro l
  induction l with
  | nil => exact fun q _ _ _ _ ↦ isSinkAdmissible_nil q
  | cons i t ih =>
    intro q hnd hloop hp hout
    rw [List.nodup_cons] at hnd
    obtain ⟨hit, hnd⟩ := hnd
    rw [List.pairwise_cons] at hp
    obtain ⟨hhead, hp⟩ := hp
    have hii : i ∈ i :: t := by simp
    have hsink : @IsSink V q i := (@isSink_iff V q i).mpr fun b ↦ by
      by_cases hbi : b = i
      · rw [hbi]
        exact hloop i hii
      · by_cases hbt : b ∈ t
        · exact hhead b hbt
        · exact hout i hii b (by simp [hbi, hbt])
    have hloop' : ∀ x ∈ t, IsEmpty (@_root_.Quiver.Hom V (reflectAt q i) x x) := fun x hx ↦ by
      rw [hom_reflectAt, @reflectHom_of_ne_of_ne V q i x x (fun hc ↦ hit (hc ▸ hx))
        (fun hc ↦ hit (hc ▸ hx))]
      exact hloop x (List.mem_cons_of_mem _ hx)
    have hp' : t.Pairwise fun x y ↦ IsEmpty (@_root_.Quiver.Hom V (reflectAt q i) x y) := by
      refine (List.Pairwise.and_mem.mp hp).imp fun {x y} h ↦ ?_
      obtain ⟨hx, hy, hxy⟩ := h
      rw [hom_reflectAt, @reflectHom_of_ne_of_ne V q i x y (fun hc ↦ hit (hc ▸ hx))
        (fun hc ↦ hit (hc ▸ hy))]
      exact hxy
    have hout' : ∀ x ∈ t, ∀ b : V, b ∉ t →
        IsEmpty (@_root_.Quiver.Hom V (reflectAt q i) x b) := by
      intro x hx b hb
      rw [hom_reflectAt]
      by_cases hbi : b = i
      · rw [hbi, @reflectHom_right V q i x]
        exact hhead x hx
      · rw [@reflectHom_of_ne_of_ne V q i x b (fun hc ↦ hit (hc ▸ hx)) hbi]
        exact hout x (List.mem_cons_of_mem _ hx) b (by simp [hbi, hb])
    exact isSinkAdmissible_cons.mpr ⟨hsink, ih (reflectAt q i) hnd hloop' hp' hout'⟩

/-- **A topological ordering is sink-admissible.** If `l` repeats no vertex, no entry of `l`
carries a loop, no arrow runs from an earlier entry of `l` to a later one — equivalently, the
target of such an arrow precedes its source — and no arrow leaves `l` for a vertex outside it,
then each entry is a sink once its predecessors have been reflected. The list need not exhaust the
vertices; `TauCeti.Quiver.isSinkAdmissible_of_pairwise_of_forall_mem` is the case where it does,
in which the last hypothesis is vacuous. -/
theorem isSinkAdmissible_of_pairwise (q : _root_.Quiver.{v} V) {l : List V} (hnd : l.Nodup)
    (hloop : ∀ x ∈ l, IsEmpty (@_root_.Quiver.Hom V q x x))
    (hp : l.Pairwise fun x y ↦ IsEmpty (@_root_.Quiver.Hom V q x y))
    (hout : ∀ x ∈ l, ∀ b : V, b ∉ l → IsEmpty (@_root_.Quiver.Hom V q x b)) :
    IsSinkAdmissible q l :=
  isSinkAdmissible_of_pairwise_aux l q hnd hloop hp hout

/-- A repetition-free list of all the vertices along which no arrow runs forwards, no vertex
carrying a loop, is sink-admissible: this is the case of
`TauCeti.Quiver.isSinkAdmissible_of_pairwise` in which nothing lies outside the list, so no arrow
can leave it. Such a list is a sink-admissible *ordering*, the input the Coxeter functor is
assembled from. -/
theorem isSinkAdmissible_of_pairwise_of_forall_mem (q : _root_.Quiver.{v} V) {l : List V}
    (hnd : l.Nodup) (hall : ∀ v : V, v ∈ l)
    (hloop : ∀ v : V, IsEmpty (@_root_.Quiver.Hom V q v v))
    (hp : l.Pairwise fun x y ↦ IsEmpty (@_root_.Quiver.Hom V q x y)) :
    IsSinkAdmissible q l :=
  isSinkAdmissible_of_pairwise q hnd (fun x _ ↦ hloop x) hp fun _ _ b hb ↦ absurd (hall b) hb

/-! ### Loops along a sink-admissible ordering -/

/-- **No vertex of a sink-admissible list carries a loop.** This is the looplessness hypothesis
under which the composite of the simple reflections along the list preserves the Tits form. -/
theorem IsSinkAdmissible.isEmpty_hom_self {q : _root_.Quiver.{v} V} {l : List V}
    (hl : IsSinkAdmissible q l) {i : V} (hi : i ∈ l) :
    IsEmpty (@_root_.Quiver.Hom V q i i) := by
  induction l generalizing q with
  | nil => simp at hi
  | cons j l ih =>
    rw [isSinkAdmissible_cons] at hl
    by_cases hij : i = j
    · subst hij
      exact @IsSink.isEmpty_hom_self V q i hl.1
    · have h := ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)
      rwa [hom_reflectAt, reflectHom_of_ne_of_ne hij hij] at h

/-! ### Existence for a finite acyclic quiver -/

variable [q : _root_.Quiver.{v} V]

/-- **Every finite acyclic quiver has a sink-admissible ordering of its vertices**: a list without
repetitions containing every vertex, each entry of which is a sink once its predecessors have been
reflected. This is what lets the reflection functors at the successive vertices be composed into
the Coxeter functor, and by `TauCeti.Quiver.reflectList_eq_self` the composite returns to the
original quiver. -/
theorem IsAcyclic.exists_isSinkAdmissible [Finite V] (h : IsAcyclic V) :
    ∃ l : List V, l.Nodup ∧ (∀ v : V, v ∈ l) ∧ IsSinkAdmissible q l := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨l, hnd, hmem, hp⟩ := h.exists_pairwise_isEmpty_hom Finset.univ
  have hall : ∀ v : V, v ∈ l := fun v ↦ (hmem v).mpr (Finset.mem_univ v)
  exact ⟨l, hnd, hall,
    isSinkAdmissible_of_pairwise_of_forall_mem q hnd hall (fun v ↦ h.isEmpty_hom_self v) hp⟩

end Quiver

end TauCeti
