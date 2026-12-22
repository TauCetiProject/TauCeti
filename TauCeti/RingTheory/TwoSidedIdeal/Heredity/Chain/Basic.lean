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
def _root_.TauCeti.HasHeredityChain (A : Type*) [Ring A] : Prop :=
  ∃ l, IsHeredityChain (⊥ : TwoSidedIdeal A) ⊤ l

open TauCeti

variable {I J K : TwoSidedIdeal A} {l r : List (TwoSidedIdeal A)}

/-- Read off the inclusion and the layer of a step. -/
theorem isHeredityStep_iff :
    IsHeredityStep I J ↔ I < J ∧ (J.map (Quotient.mk I)).IsLeftHeredity :=
  Iff.rfl

/-- Read a chain as consecutive layers and an endpoint. -/
theorem isHeredityChain_iff :
    IsHeredityChain I J l ↔ (I :: l).IsChain IsHeredityStep ∧ (I :: l).getLast? = some J :=
  Iff.rfl

/-- A heredity step is a strict inclusion. -/
theorem IsHeredityStep.lt (e : IsHeredityStep I J) : I < J := e.1

/-- The layer of a heredity step is a left heredity ideal. -/
theorem IsHeredityStep.isLeftHeredity_map_mk (e : IsHeredityStep I J) :
    (J.map (Quotient.mk I)).IsLeftHeredity := e.2

/-- Consecutive terms form heredity steps. -/
theorem IsHeredityChain.isChain (h : IsHeredityChain I J l) :
    (I :: l).IsChain IsHeredityStep := h.1

/-- The last term of the chain is the prescribed endpoint. -/
theorem IsHeredityChain.getLast?_eq (h : IsHeredityChain I J l) :
    (I :: l).getLast? = some J := h.2

/-- A full chain starts at zero and ends at the whole ring. -/
theorem _root_.TauCeti.hasHeredityChain_iff :
    HasHeredityChain A ↔ ∃ l, IsHeredityChain (⊥ : TwoSidedIdeal A) ⊤ l :=
  Iff.rfl

/-- It suffices to compare step tests above the starting ideal. Every successful
test then propagates the lower bound to the next ideal. -/
theorem isHeredityChain_iff_isChain_of_step_iff {R : TwoSidedIdeal A → TwoSidedIdeal A → Prop}
    (h : ∀ U V, I ≤ U → (IsHeredityStep U V ↔ R U V)) :
    IsHeredityChain I J l ↔ (I :: l).IsChain R ∧ (I :: l).getLast? = some J := by
  rw [isHeredityChain_iff]
  apply and_congr_left'
  constructor
  · intro hs
    have hle := List.IsChain.induction (I ≤ ·) _ hs (fun _ _ e hu ↦ hu.trans e.lt.le)
      (fun _ ↦ le_rfl)
    exact hs.imp_of_mem_imp fun U V hu _ ↦ (h U V (hle U hu)).mp
  · intro hs
    have hle := List.IsChain.induction (I ≤ ·) _ hs
      (fun U V e hu ↦ hu.trans ((h U V hu).mpr e).lt.le) (fun _ ↦ le_rfl)
    exact hs.imp_of_mem_imp fun U V hu _ ↦ (h U V (hle U hu)).mpr

/-- An injective map preserving and reflecting steps above the starting ideal
preserves and reflects chains with their endpoints. -/
theorem isHeredityChain_map_iff {B : Type*} [Ring B] (f : TwoSidedIdeal A → TwoSidedIdeal B)
    (hf : Function.Injective f)
    (h : ∀ U V, I ≤ U → (IsHeredityStep (f U) (f V) ↔ IsHeredityStep U V)) :
    IsHeredityChain (f I) (f J) (l.map f) ↔ IsHeredityChain I J l := by
  rw [isHeredityChain_iff, List.isChain_cons_map, ← List.map_cons, List.getLast?_map,
    (Option.map_injective hf).eq_iff' (show (some J).map f = some (f J) from rfl)]
  exact (isHeredityChain_iff_isChain_of_step_iff fun U V hu ↦ (h U V hu).symm).symm

/-- The empty chain joins precisely equal endpoints. -/
@[simp]
theorem isHeredityChain_nil_iff : IsHeredityChain I J [] ↔ I = J := by
  simp [IsHeredityChain]

/-- Separate the first heredity layer from the remaining chain. -/
@[simp]
theorem isHeredityChain_cons_iff :
    IsHeredityChain I J (K :: l) ↔ IsHeredityStep I K ∧ IsHeredityChain K J l := by
  simp only [IsHeredityChain, List.isChain_cons_cons, List.getLast?_cons_cons, and_assoc]

/-- A single step gives a chain of length one and conversely. -/
theorem isHeredityChain_singleton_iff : IsHeredityChain I J [K] ↔ IsHeredityStep I K ∧ K = J :=
  isHeredityChain_cons_iff.trans (and_congr_right' isHeredityChain_nil_iff)

namespace IsHeredityChain

/-- All the recorded ideals occur in strictly increasing order. -/
theorem pairwise (h : IsHeredityChain I J l) : (I :: l).Pairwise (· < ·) :=
  (h.isChain.imp (S := (· < ·)) fun _ _ e ↦ e.lt).pairwise

/-- Every recorded ideal strictly contains the starting ideal. -/
theorem lt_of_mem (h : IsHeredityChain I J l) (hk : K ∈ l) : I < K :=
  (List.pairwise_cons.mp h.pairwise).1 K hk

/-- The starting ideal is contained in the endpoint. -/
theorem le (h : IsHeredityChain I J l) : I ≤ J := by
  exact List.IsChain.induction (I ≤ ·) _ h.isChain (fun _ _ e hle ↦ hle.trans e.lt.le)
    (fun _ ↦ le_rfl) J (List.mem_of_getLast? h.getLast?_eq)

/-- A chain returns to its starting ideal only when it has no steps. -/
theorem eq_iff_eq_nil (h : IsHeredityChain I J l) : I = J ↔ l = [] := by
  cases l with
  | nil => simp [isHeredityChain_nil_iff.mp h]
  | cons K l =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    simp [(lt_of_lt_of_le e.lt ht.le).ne]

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
  exact ⟨a ++ [K], b, by simp, ⟨(List.isChain_cons_split.mp h.isChain).1, by
      rw [← List.cons_append, List.getLast?_concat]⟩,
    ⟨(List.isChain_cons_split.mp h.isChain).2, by
      have ht := h.getLast?_eq
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ht
      exact ht⟩⟩

/-- The endpoint is always present in the list including the starting ideal. -/
theorem IsHeredityChain.end_mem (h : IsHeredityChain I J l) : J ∈ I :: l :=
  List.mem_of_getLast? h.getLast?_eq

/-- A ring with a single element admits the empty full chain. -/
theorem _root_.TauCeti.hasHeredityChain_of_subsingleton [Subsingleton A] : HasHeredityChain A :=
  ⟨[], isHeredityChain_nil_iff.mpr (Subsingleton.elim _ _)⟩

end TwoSidedIdeal
