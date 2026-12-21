/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Transport
import TauCeti.RingTheory.TwoSidedIdeal.SuccessiveQuotients

/-!
# Heredity chains above a fixed ideal

The ideal correspondence for a quotient identifies the heredity steps above
the kernel with those in the quotient. The third isomorphism theorem identifies
the rings in which projectivity of the layers is tested. Mapping and pulling
back preserve the actual lists of layers, so no steps are lost.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] {I J K : TwoSidedIdeal A}

/-- The first layer can be tested in the original ring. -/
theorem isHeredityStep_bot_iff :
    IsHeredityStep ⊥ J ↔ J ≠ ⊥ ∧ J.IsLeftHeredity := by
  rw [isHeredityStep_iff, bot_lt_iff_ne_bot,
    ← isLeftHeredity_map_equiv_iff (Quotient.quotientBotEquiv A), Quotient.map_quotientBotEquiv]

/-- Passing to a quotient by an ideal contained in the lower endpoint
preserves and reflects the heredity step. -/
theorem isHeredityStep_map_mk_iff (hi : I ≤ J) (hk : I ≤ K) :
    IsHeredityStep (J.map (Quotient.mk I)) (K.map (Quotient.mk I)) ↔ IsHeredityStep J K := by
  rw [isHeredityStep_iff, isHeredityStep_iff,
    ← isLeftHeredity_map_equiv_iff (Quotient.quotientQuotientEquiv hi),
    Quotient.map_quotientQuotientEquiv]
  apply and_congr_left'
  simpa only [Quotient.comapMkRelIso_symm_apply, Subtype.mk_lt_mk] using
    (Quotient.comapMkRelIso I).symm.lt_iff_lt (x := ⟨J, hi⟩) (y := ⟨K, hk⟩)

section Lift

variable {U V : TwoSidedIdeal (A ⧸ I)}

/-- Inverse images of consecutive ideals give precisely the same heredity test. -/
@[simp]
theorem isHeredityStep_comap_mk_iff :
    IsHeredityStep (U.comap (Quotient.mk I)) (V.comap (Quotient.mk I)) ↔
      IsHeredityStep U V := by
  let e := Quotient.comapMkRelIso I
  have h := isHeredityStep_map_mk_iff (I := I) (J := (e U).val) (K := (e V).val)
    (e U).property (e V).property
  rw [← Quotient.comapMkRelIso_symm_apply, ← Quotient.comapMkRelIso_symm_apply] at h
  simpa only [e, OrderIso.symm_apply_apply, Quotient.comapMkRelIso_apply] using h.symm

/-- A list in the quotient forms a heredity chain precisely when its
termwise inverse image does. -/
@[simp]
theorem isHeredityChain_comap_mk_iff {l : List (TwoSidedIdeal (A ⧸ I))} :
    IsHeredityChain (U.comap (Quotient.mk I)) (V.comap (Quotient.mk I))
      (l.map (comap (Quotient.mk I))) ↔ IsHeredityChain U V l := by
  induction l generalizing U with
  | nil =>
    rw [List.map_nil, isHeredityChain_nil_iff, isHeredityChain_nil_iff]
    rw [← Quotient.comapMkRelIso_apply, ← Quotient.comapMkRelIso_apply,
      Subtype.val_inj, (Quotient.comapMkRelIso I).injective.eq_iff]
  | cons W l ih =>
    rw [List.map_cons, isHeredityChain_cons_iff, isHeredityChain_cons_iff,
      isHeredityStep_comap_mk_iff, ih]

/-- Pulling a full chain back along the quotient map gives a chain from
the kernel to the top ideal and conversely. -/
theorem isHeredityChain_comap_mk_bot_top_iff {l : List (TwoSidedIdeal (A ⧸ I))} :
    IsHeredityChain I ⊤ (l.map (comap (Quotient.mk I))) ↔ IsHeredityChain ⊥ ⊤ l := by
  have h := isHeredityChain_comap_mk_iff (I := I) (U := ⊥) (V := ⊤) (l := l)
  rwa [Quotient.comap_mk_eq_iff_eq_bot.mpr rfl, Quotient.comap_mk_eq_top_iff.mpr rfl] at h

end Lift

variable {l : List (TwoSidedIdeal A)}

/-- Quotient a chain by an ideal below its starting point. -/
theorem IsHeredityChain.map_mk (h : IsHeredityChain J K l) (hi : I ≤ J) :
    IsHeredityChain (J.map (Quotient.mk I)) (K.map (Quotient.mk I))
      (l.map (map (Quotient.mk I))) := by
  induction l generalizing J with
  | nil =>
    rw [List.map_nil, isHeredityChain_nil_iff, isHeredityChain_nil_iff.mp h]
  | cons M l ih =>
    obtain ⟨e, ht⟩ := isHeredityChain_cons_iff.mp h
    have hm := hi.trans (isHeredityStep_iff.mp e).1.le
    exact isHeredityChain_cons_iff.mpr
      ⟨(isHeredityStep_map_mk_iff hi hm).mpr e, ih ht hm⟩

/-- Quotienting a chain by its initial ideal and lifting it back recovers
every intermediate ideal, in the same order. -/
theorem IsHeredityChain.comap_map_mk (h : IsHeredityChain I J l) :
    (l.map (map (Quotient.mk I))).map (comap (Quotient.mk I)) = l := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun K hk ↦ ?_).trans (List.map_id _)
  exact (TwoSidedIdeal.comap_map_mk K I).trans (sup_eq_left.mpr (h.lt_of_mem hk).le)

/-- A chain from an ideal to the top descends to a full chain. -/
theorem IsHeredityChain.quotient (h : IsHeredityChain I ⊤ l) :
    IsHeredityChain ⊥ ⊤ (l.map (map (Quotient.mk I))) :=
  isHeredityChain_comap_mk_bot_top_iff.mp (by rw [h.comap_map_mk]; exact h)

/-- Full chains in a quotient correspond to upper parts of chains in the ring,
with the same number of layers. -/
theorem exists_isHeredityChain_quotient_iff (I : TwoSidedIdeal A) (n : ℕ) :
    (∃ l : List (TwoSidedIdeal (A ⧸ I)), IsHeredityChain ⊥ ⊤ l ∧ l.length = n) ↔
      ∃ l, IsHeredityChain I ⊤ l ∧ l.length = n := by
  constructor
  · rintro ⟨l, h, rfl⟩
    exact ⟨_, isHeredityChain_comap_mk_bot_top_iff.mpr h, List.length_map _⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨_, h.quotient, List.length_map _⟩

/-- Existence of a full chain in a quotient is the existence of a chain
from the kernel to the whole ring. -/
theorem hasHeredityChain_quotient_iff :
    HasHeredityChain (A ⧸ I) ↔ ∃ l, IsHeredityChain I ⊤ l := by
  rw [hasHeredityChain_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, isHeredityChain_comap_mk_bot_top_iff.mpr h⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.quotient⟩⟩

end TwoSidedIdeal
