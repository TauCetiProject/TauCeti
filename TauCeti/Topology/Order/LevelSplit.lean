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

This file provides this splitting as a homeomorphism (`TauCeti.levelSplitHomeomorph`), its
associativity (`TauCeti.levelSplitHomeomorph_symm_assoc`), and the existence of finitely many levels
separating the points of a finite set (`Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty`).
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

variable {ι α X : Type*} [LinearOrder α] [TopologicalSpace X] {c : ι → α} {a b d : α}

/-- **Splitting a record at a value.** If no level `c i` is equal to `b ∈ [a, d]`, a family indexed
by the levels strictly between `a` and `d` is a pair of a family on the levels above `b` and a
family on the levels below `b`. -/
def levelSplitHomeomorph (hab : a ≤ b) (hbd : b ≤ d) (hb : ∀ i, c i ≠ b) :
    (c ⁻¹' Ioo a d → X) ≃ₜ (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X) where
  toFun w := (fun i ↦ w ⟨i, hab.trans_lt i.property.1, i.property.2⟩,
    fun i ↦ w ⟨i, i.property.1, i.property.2.trans_le hbd⟩)
  invFun p i := if h : b < c i then p.1 ⟨i, h, i.property.2⟩
    else p.2 ⟨i, i.property.1, lt_of_le_of_ne (not_lt.1 h) (hb i)⟩
  left_inv w := by
    funext i
    dsimp only
    split_ifs <;> rfl
  right_inv p := Prod.ext (funext fun i ↦ dite_eq_left i.property.1)
    (funext fun i ↦ dite_eq_right i.property.2.not_gt)
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i ↦ by
    split_ifs <;> fun_prop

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

/-- Above `b`, the family put together from two parts is the first part. -/
theorem levelSplitHomeomorph_symm_apply_of_lt (p : (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X))
    {i : c ⁻¹' Ioo a d} (h : b < c i) :
    (levelSplitHomeomorph hab hbd hb).symm p i = p.1 ⟨i, h, i.property.2⟩ :=
  dite_eq_left h

/-- Below `b`, the family put together from two parts is the second part. -/
theorem levelSplitHomeomorph_symm_apply_of_gt (p : (c ⁻¹' Ioo b d → X) × (c ⁻¹' Ioo a b → X))
    {i : c ⁻¹' Ioo a d} (h : c i < b) :
    (levelSplitHomeomorph hab hbd hb).symm p i = p.2 ⟨i, i.property.1, h⟩ :=
  dite_eq_right h.not_gt

/-- **Putting families together is associative.** For `a ≤ b ≤ b' ≤ d`, putting together a family
above `b'`, one between `b` and `b'` and one below `b` does not depend on the order. -/
theorem levelSplitHomeomorph_symm_assoc {b' : α} (hbb' : b ≤ b') (hb'd : b' ≤ d)
    (hb' : ∀ i, c i ≠ b') (u : c ⁻¹' Ioo b' d → X) (v : c ⁻¹' Ioo b b' → X)
    (w : c ⁻¹' Ioo a b → X) :
    (levelSplitHomeomorph hab (hbb'.trans hb'd) hb).symm
        ((levelSplitHomeomorph hbb' hb'd hb').symm (u, v), w) =
      (levelSplitHomeomorph (hab.trans hbb') hb'd hb').symm
        (u, (levelSplitHomeomorph hab hbb' hb).symm (v, w)) := by
  funext i
  rcases lt_or_gt_of_ne (hb i) with h | h
  · rw [levelSplitHomeomorph_symm_apply_of_gt _ _ _ _ h,
      levelSplitHomeomorph_symm_apply_of_gt _ _ _ _ (h.trans_le hbb')]
    exact (levelSplitHomeomorph_symm_apply_of_gt hab hbb' hb (v, w)
      (i := ⟨i, i.property.1, h.trans_le hbb'⟩) h).symm
  · rw [levelSplitHomeomorph_symm_apply_of_lt _ _ _ _ h]
    rcases lt_or_gt_of_ne (hb' i) with h' | h'
    · rw [levelSplitHomeomorph_symm_apply_of_gt _ _ _ _ h']
      exact (levelSplitHomeomorph_symm_apply_of_gt hbb' hb'd hb' (u, v)
        (i := ⟨i, h, i.property.2⟩) h').trans
          (levelSplitHomeomorph_symm_apply_of_lt hab hbb' hb (v, w)
            (i := ⟨i, i.property.1, h'⟩) h).symm
    · rw [levelSplitHomeomorph_symm_apply_of_lt _ _ _ _ h']
      exact levelSplitHomeomorph_symm_apply_of_lt hbb' hb'd hb' (u, v)
        (i := ⟨i, h, i.property.2⟩) h'

end TauCeti
