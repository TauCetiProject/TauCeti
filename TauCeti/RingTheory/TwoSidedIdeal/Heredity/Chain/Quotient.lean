/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic

/-!
# Heredity chains above a fixed ideal

The ideal correspondence for a quotient identifies the heredity steps above
the kernel with those in the quotient. The third isomorphism theorem identifies
the rings in which projectivity of the layers is tested. Mapping and pulling
back preserve the actual lists of layers, so no steps are lost.
-/

public section

namespace TwoSidedIdeal

open TauCeti

variable {A : Type*} [Ring A] {I J K : TwoSidedIdeal A}

section Equiv

variable {B : Type*} [Ring B]

/-- A ring equivalence preserves and reflects heredity steps. -/
@[simp]
theorem isHeredityStep_map_equiv_iff (e : A ≃+* B) :
    IsHeredityStep (I.map e) (J.map e) ↔ IsHeredityStep I J := by
  rw [isHeredityStep_iff, isHeredityStep_iff,
    ← RingEquiv.isLeftHeredity_map_equiv_iff (Quotient.congr e I),
    Quotient.map_congr_map_mk]
  apply and_congr_left'
  rw [map_equiv_eq_mapTwoSidedIdeal, map_equiv_eq_mapTwoSidedIdeal]
  exact e.mapTwoSidedIdeal.lt_iff_lt

/-- A ring equivalence transports the endpoints and every layer of a heredity chain. -/
@[simp]
theorem isHeredityChain_map_equiv_iff (e : A ≃+* B) {l : List (TwoSidedIdeal A)} :
    IsHeredityChain (I.map e) (J.map e) (l.map (map e)) ↔ IsHeredityChain I J l := by
  refine isHeredityChain_map_iff (map e) ?_ (fun _ _ _ ↦ isHeredityStep_map_equiv_iff e)
  rw [show map e = e.mapTwoSidedIdeal from funext (map_equiv_eq_mapTwoSidedIdeal e)]
  exact e.mapTwoSidedIdeal.injective

/-- A full heredity chain transfers along a ring equivalence. -/
theorem _root_.RingEquiv.hasHeredityChain (e : A ≃+* B) (h : HasHeredityChain A) :
    HasHeredityChain B := by
  obtain ⟨l, hl⟩ := hasHeredityChain_iff.mp h
  refine hasHeredityChain_iff.mpr ⟨l.map (map e), ?_⟩
  have hc := (isHeredityChain_map_equiv_iff e).mpr hl
  rwa [map_equiv_eq_mapTwoSidedIdeal, map_equiv_eq_mapTwoSidedIdeal,
    OrderIso.map_bot, OrderIso.map_top] at hc

/-- Existence of a full heredity chain is invariant under ring equivalence. -/
theorem _root_.RingEquiv.hasHeredityChain_iff (e : A ≃+* B) :
    HasHeredityChain A ↔ HasHeredityChain B :=
  ⟨e.hasHeredityChain, e.symm.hasHeredityChain⟩

end Equiv

/-- The first layer can be tested in the original ring. -/
@[simp]
theorem isHeredityStep_bot_iff :
    IsHeredityStep ⊥ J ↔ J ≠ ⊥ ∧ J.IsLeftHeredity := by
  rw [isHeredityStep_iff, bot_lt_iff_ne_bot,
    ← RingEquiv.isLeftHeredity_map_equiv_iff (Quotient.quotientBotEquiv A),
    Quotient.map_quotientBotEquiv]

/-- Passing to a quotient by an ideal contained in both candidate endpoints
preserves and reflects the heredity step. -/
theorem isHeredityStep_map_mk_iff (hi : I ≤ J) (hk : I ≤ K) :
    IsHeredityStep (J.map (Quotient.mk I)) (K.map (Quotient.mk I)) ↔ IsHeredityStep J K := by
  rw [isHeredityStep_iff, isHeredityStep_iff,
    ← RingEquiv.isLeftHeredity_map_equiv_iff (Quotient.quotientQuotientEquivQuotient hi),
    Quotient.map_quotientQuotientEquivQuotient]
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
  refine isHeredityChain_map_iff _ ?_ (fun _ _ _ ↦ isHeredityStep_comap_mk_iff)
  intro X Y h
  apply (Quotient.comapMkRelIso I).injective
  apply Subtype.ext
  rwa [Quotient.comapMkRelIso_apply, Quotient.comapMkRelIso_apply]

/-- Pulling a full chain back along the quotient map gives a chain from
the kernel to the top ideal and conversely. -/
@[simp]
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
    have hm := hi.trans e.lt.le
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
theorem _root_.TauCeti.hasHeredityChain_quotient_iff :
    HasHeredityChain (A ⧸ I) ↔ ∃ l, IsHeredityChain I ⊤ l := by
  rw [hasHeredityChain_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, isHeredityChain_comap_mk_bot_top_iff.mpr h⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.quotient⟩⟩

end TwoSidedIdeal
