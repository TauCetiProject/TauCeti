/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import TauCeti.RingTheory.TwoSidedIdeal.Basic

/-!
# Finite heredity chains

A step from `I` to `J` requires strict inclusion and left heredity of the image
of `J` in the quotient by `I`. We allow arbitrary endpoints to support cutting
and concatenating chains. The list records the successive ideals after the
initial one, so its length counts the steps. In particular a full chain in
the zero ring has length zero.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4. We use left modules and list the ideals in
  increasing order.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [Ring A]

/-- A strict inclusion whose layer is a left heredity ideal in the lower quotient. -/
def IsHeredityStep (I J : TwoSidedIdeal A) : Prop :=
  I < J ∧ (J.map (Quotient.mk I)).IsLeftHeredity

/-- A finite chain from `I` to `J` with left heredity layers.
The list omits the starting ideal and includes the endpoint for a nonempty chain. -/
def IsHeredityChain (I J : TwoSidedIdeal A) (l : List (TwoSidedIdeal A)) : Prop :=
  (I :: l).IsChain IsHeredityStep ∧ (I :: l).getLast? = some J

/-- Existence of a full finite heredity chain. This condition makes sense
without a finiteness hypothesis on the ring. -/
def HasHeredityChain (A : Type*) [Ring A] : Prop :=
  ∃ l, IsHeredityChain (⊥ : TwoSidedIdeal A) ⊤ l

variable {I J K : TwoSidedIdeal A} {l r : List (TwoSidedIdeal A)}

/-- Read off the inclusion and the layer of a step. -/
theorem isHeredityStep_iff :
    IsHeredityStep I J ↔ I < J ∧ (J.map (Quotient.mk I)).IsLeftHeredity :=
  Iff.rfl

/-- Read a chain as consecutive layers and an endpoint. -/
theorem isHeredityChain_iff :
    IsHeredityChain I J l ↔ (I :: l).IsChain IsHeredityStep ∧ (I :: l).getLast? = some J :=
  Iff.rfl

/-- A full chain starts at zero and ends at the whole ring. -/
theorem hasHeredityChain_iff :
    HasHeredityChain A ↔ ∃ l, IsHeredityChain (⊥ : TwoSidedIdeal A) ⊤ l :=
  Iff.rfl

/-- The empty chain joins precisely equal endpoints. -/
@[simp]
theorem isHeredityChain_nil_iff : IsHeredityChain I J [] ↔ I = J := by
  simp [IsHeredityChain]

/-- Separate the first heredity layer from the remaining chain. -/
theorem isHeredityChain_cons_iff :
    IsHeredityChain I J (K :: l) ↔ IsHeredityStep I K ∧ IsHeredityChain K J l := by
  simp only [IsHeredityChain, List.isChain_cons_cons, List.getLast?_cons_cons, and_assoc]

/-- A single step gives a chain of length one and conversely. -/
@[simp]
theorem isHeredityChain_singleton_iff : IsHeredityChain I J [K] ↔ IsHeredityStep I K ∧ K = J :=
  isHeredityChain_cons_iff.trans (and_congr_right' isHeredityChain_nil_iff)

namespace IsHeredityChain

/-- All the recorded ideals occur in strictly increasing order. -/
theorem pairwise (h : IsHeredityChain I J l) : (I :: l).Pairwise (· < ·) :=
  (h.1.imp (S := (· < ·)) fun _ _ e ↦ e.1).pairwise

/-- Every recorded ideal strictly contains the starting ideal. -/
theorem lt_of_mem (h : IsHeredityChain I J l) (hk : K ∈ l) : I < K :=
  (List.pairwise_cons.mp h.pairwise).1 K hk

/-- The starting ideal is contained in the endpoint. -/
theorem le (h : IsHeredityChain I J l) : I ≤ J := by
  induction l generalizing I with
  | nil => exact (isHeredityChain_nil_iff.mp h).le
  | cons K l ih =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    exact e.1.le.trans (ih ht)

/-- A chain returns to its starting ideal only when it has no steps. -/
theorem eq_iff_nil (h : IsHeredityChain I J l) : I = J ↔ l = [] := by
  cases l with
  | nil => simp [isHeredityChain_nil_iff.mp h]
  | cons K l =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    simp [(lt_of_lt_of_le e.1 ht.le).ne]

/-- Concatenation does not repeat the common endpoint. -/
theorem append (h : IsHeredityChain I J l) (g : IsHeredityChain J K r) :
    IsHeredityChain I K (l ++ r) := by
  induction l generalizing I with
  | nil => rwa [List.nil_append, isHeredityChain_nil_iff.mp h]
  | cons M l ih =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    exact isHeredityChain_cons_iff.mpr ⟨e, ih ht⟩

end IsHeredityChain

/-- Cutting at a specified position produces exactly two chains with a common endpoint. -/
theorem isHeredityChain_append_iff :
    IsHeredityChain I J (l ++ r) ↔
      ∃ K, IsHeredityChain I K l ∧ IsHeredityChain K J r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, a, b⟩ ↦ a.append b⟩
  induction l generalizing I with
  | nil => exact ⟨I, isHeredityChain_nil_iff.mpr rfl, h⟩
  | cons M l ih =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    obtain ⟨K, a, b⟩ := ih ht
    exact ⟨K, isHeredityChain_cons_iff.mpr ⟨e, a⟩, b⟩

/-- Cut at an ideal in the chain, including the initial ideal. -/
theorem IsHeredityChain.split_of_mem (h : IsHeredityChain I J l) (hk : K ∈ I :: l) :
    ∃ a b, l = a ++ b ∧ IsHeredityChain I K a ∧ IsHeredityChain K J b := by
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨[], l, rfl, isHeredityChain_nil_iff.mpr rfl, h⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hk
  exact ⟨a ++ [K], b, by simp, ⟨(List.isChain_cons_split.mp h.1).1, by
      rw [← List.cons_append, List.getLast?_concat]⟩,
    ⟨(List.isChain_cons_split.mp h.1).2, by
      have ht := h.2
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ht
      exact ht⟩⟩

/-- The endpoint is always present in the list including the starting ideal. -/
theorem IsHeredityChain.end_mem (h : IsHeredityChain I J l) : J ∈ I :: l := by
  obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp h.2
  rw [ha]
  simp

/-- A ring with a single element admits the empty full chain. -/
theorem hasHeredityChain_of_subsingleton [Subsingleton A] : HasHeredityChain A :=
  ⟨[], isHeredityChain_nil_iff.mpr (Subsingleton.elim _ _)⟩

end TwoSidedIdeal
