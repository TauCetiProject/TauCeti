/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Splitting families indexed by levels

Let `c : ι → α` be a family of levels in a linear order. In Morse theory and in Floer theory a
trajectory between two critical points is recorded by its points on the levels strictly between
their critical values `a < d`, that is by a family indexed by `c ⁻¹' Ioo a d`. If a trajectory
breaks at a critical point of value `b ∈ [a, d]`, and no level is equal to `b`, its record consists
of a family on the levels above `b` and a family on the levels below `b`.

Conversely, a family `u` on the levels between `b` and `d` and a family `v` on the levels between
`a` and `b` are **concatenated** at `b` (`TauCeti.concatLevelRecords`): the concatenation is `u`
above `b` and `v` below `b`. Concatenation is continuous, commutes with maps of the values, and is
strictly associative, with the families on no level as units. For `a ≤ b ≤ d` it is the inverse of
the splitting, which is a homeomorphism (`TauCeti.levelSplitHomeomorph`).

The file also proves that finitely many levels separate the points of a finite set
(`Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty`).

## Main definitions

* `TauCeti.concatLevelRecords`: the concatenation of two families at a value `b`.
* `TauCeti.levelSplitHomeomorph`: the splitting of a family at a value `b`, as a homeomorphism.

## Main results

* `TauCeti.concatLevelRecords_assoc`: concatenation is associative.
* `TauCeti.continuous_concatLevelRecords`: concatenation is continuous.
* `Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty`: finitely many levels separate the points
  of a finite set.
-/

public section

open Set

/-- **Separating finitely many points.** In a dense linear order, for every finite set `s` there is
a finite set `C` disjoint from `s` that contains a point strictly between any two points of `s`. -/
theorem Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty {α : Type*} [LinearOrder α]
    [DenselyOrdered α] {s : Set α} (hs : s.Finite) :
    ∃ C : Set α, C.Finite ∧ Disjoint C s ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → (C ∩ Ioo a b).Nonempty := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨∅, finite_empty, empty_disjoint s, fun a ↦ isEmptyElim a⟩
  have hex (p : α × α) (hp : p.1 < p.2) : ∃ x, x ∈ Ioo p.1 p.2 \ s :=
    ((Ioo_infinite hp).sdiff hs).nonempty
  choose! x hx using hex
  refine ⟨x '' ((s ×ˢ s) ∩ {p | p.1 < p.2}), ((hs.prod hs).inter_of_left _).image x, ?_,
    fun a ha b hb hab ↦ ⟨x (a, b), mem_image_of_mem x ⟨⟨ha, hb⟩, hab⟩, (hx (a, b) hab).1⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩
  exact (hx p hp.2).2

namespace TauCeti

variable {ι α X Y : Type*} [LinearOrder α] {c : ι → α} {a b d : α}

/-! ### Concatenation of families -/

variable (c) in
/-- **Concatenation of records.** Families `u` on the levels of `c` between `b` and `d` and `v` on
those between `a` and `b`, none of which is equal to `b`, give the family on the levels between `a`
and `d` that is `u` above `b` and `v` below `b`. -/
def concatLevelRecords (hb : ∀ i, c i ≠ b) (u : c ⁻¹' Ioo b d → X) (v : c ⁻¹' Ioo a b → X)
    (i : c ⁻¹' Ioo a d) : X :=
  if h : b < c i then u ⟨i, h, i.property.2⟩
  else v ⟨i, i.property.1, lt_of_le_of_ne (not_lt.1 h) (hb i)⟩

section Concat

variable (hb : ∀ i, c i ≠ b) (u : c ⁻¹' Ioo b d → X) (v : c ⁻¹' Ioo a b → X)

/-- Above `b`, a concatenation of records at `b` is the first record. -/
theorem concatLevelRecords_of_lt {i : c ⁻¹' Ioo a d} (h : b < c i) :
    concatLevelRecords c hb u v i = u ⟨i, h, i.property.2⟩ :=
  dite_eq_left h

/-- Below `b`, a concatenation of records at `b` is the second record. -/
theorem concatLevelRecords_of_gt {i : c ⁻¹' Ioo a d} (h : c i < b) :
    concatLevelRecords c hb u v i = v ⟨i, i.property.1, h⟩ :=
  dite_eq_right h.not_gt

/-- **The values of a concatenation of records are those of the two records.** If every value of
`u` and every value of `v` satisfies `P` at its level, so does every value of their
concatenation. -/
theorem concatLevelRecords_induction {P : ι → X → Prop}
    (h₁ : ∀ i : c ⁻¹' Ioo b d, P i (u i)) (h₂ : ∀ i : c ⁻¹' Ioo a b, P i (v i))
    (i : c ⁻¹' Ioo a d) : P i (concatLevelRecords c hb u v i) := by
  rcases lt_or_gt_of_ne (hb i) with h | h
  · rw [concatLevelRecords_of_gt hb u v h]
    exact h₂ ⟨i, i.property.1, h⟩
  · rw [concatLevelRecords_of_lt hb u v h]
    exact h₁ ⟨i, h, i.property.2⟩

/-- **Concatenation at the upper end is trivial.** No level lies strictly between `d` and itself, so
concatenating at `d` returns the second record. -/
@[simp]
theorem concatLevelRecords_self_left (hd : ∀ i, c i ≠ d) (u : c ⁻¹' Ioo d d → X)
    (v : c ⁻¹' Ioo a d → X) : concatLevelRecords c hd u v = v :=
  funext fun i ↦ concatLevelRecords_of_gt hd u v i.property.2

/-- **Concatenation at the lower end is trivial.** No level lies strictly between `a` and itself, so
concatenating at `a` returns the first record. -/
@[simp]
theorem concatLevelRecords_self_right (ha : ∀ i, c i ≠ a) (u : c ⁻¹' Ioo a d → X)
    (v : c ⁻¹' Ioo a a → X) : concatLevelRecords c ha u v = u :=
  funext fun i ↦ concatLevelRecords_of_lt ha u v i.property.1

/-- **Concatenation of records is associative.** If `b' ≤ b` and no level of `c` is equal to `b` or
`b'`, concatenating at `b` and then at `b'` is concatenating at `b'` and then at `b`. -/
theorem concatLevelRecords_assoc {b' : α} (hb' : ∀ i, c i ≠ b') (hbb' : b' ≤ b)
    (u : c ⁻¹' Ioo b d → X) (v : c ⁻¹' Ioo b' b → X) (w : c ⁻¹' Ioo a b' → X) :
    concatLevelRecords c hb' (concatLevelRecords c hb u v) w =
      concatLevelRecords c hb u (concatLevelRecords c hb' v w) := by
  funext i
  -- Compare the level `c i` with `b` and `b'`; it is neither of them.
  have := hb i
  have := hb' i
  simp only [concatLevelRecords]
  split_ifs <;> first | rfl | (exfalso; grind)

/-- **Maps of the values commute with the concatenation of records.** -/
theorem comp_concatLevelRecords (g : X → Y) :
    g ∘ concatLevelRecords c hb u v = concatLevelRecords c hb (g ∘ u) (g ∘ v) :=
  funext fun _ ↦ apply_dite g _ _ _

/-- Concatenation of records is continuous. -/
@[fun_prop]
theorem continuous_concatLevelRecords [TopologicalSpace X] :
    Continuous fun w : (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X) ↦
      concatLevelRecords c hb w.1 w.2 :=
  continuous_pi fun i ↦ by
    unfold concatLevelRecords
    split_ifs <;> fun_prop

end Concat

/-! ### Splitting of families -/

variable [TopologicalSpace X]

/-- **Splitting a record at a value.** If no level `c i` is equal to `b ∈ [a, d]`, a family indexed
by the levels strictly between `a` and `d` is a pair of a family on the levels above `b` and a
family on the levels below `b`. The inverse is the concatenation at `b`. -/
def levelSplitHomeomorph (hab : a ≤ b) (hbd : b ≤ d) (hb : ∀ i, c i ≠ b) :
    (c ⁻¹' Ioo a d → X) ≃ₜ (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X) where
  toFun w := (fun i ↦ w ⟨i, hab.trans_lt i.property.1, i.property.2⟩,
    fun i ↦ w ⟨i, i.property.1, i.property.2.trans_le hbd⟩)
  invFun p := concatLevelRecords c hb p.1 p.2
  left_inv w := funext fun i ↦ by
    rcases lt_or_gt_of_ne (hb i) with h | h
    · exact concatLevelRecords_of_gt hb _ _ h
    · exact concatLevelRecords_of_lt hb _ _ h
  right_inv p := Prod.ext (funext fun i ↦ concatLevelRecords_of_lt hb p.1 p.2 i.property.1)
    (funext fun i ↦ concatLevelRecords_of_gt hb p.1 p.2 i.property.2)
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_concatLevelRecords hb

variable (hab : a ≤ b) (hbd : b ≤ d) (hb : ∀ i, c i ≠ b)

/-- The first part of the splitting is the restriction to the levels above `b`. -/
@[simp]
theorem levelSplitHomeomorph_apply_fst (w : c ⁻¹' Ioo a d → X) (i : c ⁻¹' Ioo b d) :
    (levelSplitHomeomorph hab hbd hb w).1 i = w ⟨i, hab.trans_lt i.property.1, i.property.2⟩ :=
  (rfl)

/-- The second part of the splitting is the restriction to the levels below `b`. -/
@[simp]
theorem levelSplitHomeomorph_apply_snd (w : c ⁻¹' Ioo a d → X) (i : c ⁻¹' Ioo a b) :
    (levelSplitHomeomorph hab hbd hb w).2 i = w ⟨i, i.property.1, i.property.2.trans_le hbd⟩ :=
  (rfl)

/-- The inverse of the splitting is the concatenation of records. -/
@[simp]
theorem levelSplitHomeomorph_symm_apply (p : (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X)) :
    (levelSplitHomeomorph hab hbd hb).symm p = concatLevelRecords c hb p.1 p.2 :=
  (rfl)

/-- Concatenating the two parts of a splitting gives back the record. -/
@[simp]
theorem concatLevelRecords_levelSplitHomeomorph (w : c ⁻¹' Ioo a d → X) :
    concatLevelRecords c hb (levelSplitHomeomorph hab hbd hb w).1
      (levelSplitHomeomorph hab hbd hb w).2 = w :=
  (levelSplitHomeomorph hab hbd hb).symm_apply_apply w

end TauCeti
