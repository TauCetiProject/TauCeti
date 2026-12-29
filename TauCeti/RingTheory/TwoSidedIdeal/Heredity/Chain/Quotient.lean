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
back preserve the length of the series, so no steps are lost.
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

/-- A full heredity chain transfers along a ring equivalence. -/
theorem _root_.RingEquiv.hasHeredityChain (e : A ≃+* B) (h : HasHeredityChain A) :
    HasHeredityChain B :=
  h.of_map (map e) (fun _ _ ↦ (isHeredityStep_map_equiv_iff e).mpr)
    ((map_equiv_eq_mapTwoSidedIdeal e ⊥).trans e.mapTwoSidedIdeal.map_bot)
    ((map_equiv_eq_mapTwoSidedIdeal e ⊤).trans e.mapTwoSidedIdeal.map_top)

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

/-- A nonzero heredity ideal of the quotient gives a strict step upstairs. -/
theorem isHeredityStep_comap_mk (hu : U ≠ ⊥) (hh : U.IsLeftHeredity) :
    IsHeredityStep I (U.comap (Quotient.mk I)) := by
  have e := (isHeredityStep_comap_mk_iff (I := I)).mpr (isHeredityStep_bot_iff.mpr ⟨hu, hh⟩)
  rwa [Quotient.comap_mk_eq_iff_eq_bot.mpr rfl] at e

end Lift

/-- Descend a series modulo an ideal contained in its first term. -/
-- Expose the length projection so callers can use the original Fin indices without casts.
@[expose, simps length]
def HereditySeries.quotient (s : HereditySeries A) (hi : I ≤ s.head) :
    HereditySeries (A ⧸ I) where
  length := s.length
  toFun i := (s i).map (Quotient.mk I)
  step i := (isHeredityStep_map_mk_iff (hi.trans (s.head_le i.castSucc))
    (hi.trans (s.head_le i.succ))).mpr (s.step i)

/-- Each term descends to its image. -/
@[simp]
theorem HereditySeries.quotient_apply (s : HereditySeries A) (hi : I ≤ s.head)
    (i : Fin (s.length + 1)) :
    (s.quotient hi) i = (s i).map (Quotient.mk I) := rfl

/-- The first term descends to its image. -/
@[simp]
theorem HereditySeries.head_quotient (s : HereditySeries A) (hi : I ≤ s.head) :
    (s.quotient hi).head = s.head.map (Quotient.mk I) := rfl

/-- The last term descends to its image. -/
@[simp]
theorem HereditySeries.last_quotient (s : HereditySeries A) (hi : I ≤ s.head) :
    (s.quotient hi).last = s.last.map (Quotient.mk I) := rfl

/-- Lifting back recovers every term of the original series. -/
theorem HereditySeries.comap_quotient_apply (s : HereditySeries A) (hi : I ≤ s.head)
    (i : Fin (s.length + 1)) :
    ((s.quotient hi) i).comap (Quotient.mk I) = s i := by
  rw [quotient_apply, comap_map_mk, sup_eq_left.mpr (hi.trans (s.head_le i))]

/-- Full chains in a quotient correspond to upper parts of chains in the ring,
with the same number of layers. -/
theorem exists_hereditySeries_quotient_iff (I : TwoSidedIdeal A) (n : ℕ) :
    (∃ s : HereditySeries (A ⧸ I), s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = n) ↔
      ∃ s : HereditySeries A, s.head = I ∧ s.last = ⊤ ∧ s.length = n := by
  constructor
  · rintro ⟨s, hs, ht, rfl⟩
    refine ⟨s.map ⟨comap (Quotient.mk I), fun h ↦ isHeredityStep_comap_mk_iff.mpr h⟩,
      ?_, ?_, RelSeries.map_length ..⟩
    · rw [RelSeries.head_map]
      exact Quotient.comap_mk_eq_iff_eq_bot.mpr hs
    · rw [RelSeries.last_map]
      exact Quotient.comap_mk_eq_top_iff.mpr ht
  · rintro ⟨s, hs, ht, rfl⟩
    refine ⟨s.quotient hs.ge, ?_, ?_, HereditySeries.quotient_length ..⟩
    · rw [HereditySeries.head_quotient, hs, ← Quotient.comap_mk_eq_iff_eq_bot,
        comap_map_mk, sup_idem]
    · rw [HereditySeries.last_quotient, ht, map_mk_eq_top_iff, top_sup_eq]

/-- Existence of a full chain in a quotient is the existence of a chain
from the kernel to the whole ring. -/
theorem _root_.TauCeti.hasHeredityChain_quotient_iff :
    HasHeredityChain (A ⧸ I) ↔ ∃ s : HereditySeries A, s.head = I ∧ s.last = ⊤ := by
  rw [hasHeredityChain_iff]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨t, h, h', _⟩ :=
      (exists_hereditySeries_quotient_iff I s.length).mp ⟨s, hs, ht, rfl⟩
    exact ⟨t, h, h'⟩
  · rintro ⟨s, hs, ht⟩
    obtain ⟨t, h, h', _⟩ :=
      (exists_hereditySeries_quotient_iff I s.length).mpr ⟨s, hs, ht, rfl⟩
    exact ⟨t, h, h'⟩

end TwoSidedIdeal
