/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.LeftPerfect

/-!
# Refining chains of idempotent ideals to heredity chains

V. Dlab and C. M. Ringel, *Quasi-hereditary algebras*, Illinois J. Math. 33 (1989),
Theorem 1, characterize hereditary semiprimary rings by the existence of a heredity
refinement of every chain of idempotent ideals. We reduce this refinement property
to a test on covers among idempotent two-sided ideals. The test only needs both
chain conditions on this poset, which hold in particular for left perfect rings.
In that case one can test primitive idempotents in the quotients by
idempotent ideals.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [Ring A]

/-- Two terms of a heredity series forming a cover among idempotent ideals
are consecutive and hence form a heredity step. The series can start anywhere. -/
theorem HereditySeries.isHeredityStep_of_covBy (s : HereditySeries A) {I J : Idempotents A}
    (h : I ⋖ J) (hi : I.val ∈ s) (hj : J.val ∈ s) : IsHeredityStep I.val J.val := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  have hm : StrictMono s := LTSeries.strictMono (s.ofLE (fun _ h ↦ IsHeredityStep.lt h))
  have hij : i < j := hm.lt_iff_lt.mp (by rw [hi, hj]; exact h.lt)
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
  have step : IsHeredityStep I.val (s k.succ) := hi ▸ s.step k
  -- Idempotence propagates from I across the first step, even for an arbitrary head.
  let K : Idempotents A := ⟨s k.succ, asIdeal_mul_self_of_map_mk step.lt.le I.property
    step.isLeftHeredity_map_mk.idempotent⟩
  have hkj : K ≤ J := (hm.monotone (Fin.castSucc_lt_iff_succ_le.mp hij)).trans_eq hj
  have he : K = J := hkj.eq_of_not_lt (h.2 (c := K) step.lt)
  exact congrArg Subtype.val he ▸ step

/-- If the idempotent ideals satisfy both chain conditions, every finite strict
chain of them is contained in a full heredity chain precisely when the layer of
each cover among them is a left heredity ideal in the lower quotient. -/
theorem forall_exists_hereditySeries_iff_forall_covBy (A : Type*) [Ring A]
    [WellFoundedLT (Idempotents A)] [WellFoundedGT (Idempotents A)] :
    (∀ s : LTSeries (Idempotents A), ∃ t : HereditySeries A,
      t.head = ⊥ ∧ t.last = ⊤ ∧ ∀ I : Idempotents A, I ∈ s → I.val ∈ t) ↔
    ∀ I J : Idempotents A, I ⋖ J → IsHeredityStep I.val J.val := by
  constructor
  · intro refineChain I J h
    let s : LTSeries (Idempotents A) := (RelSeries.singleton _ I).snoc J
      (by rw [RelSeries.last_singleton]; exact h.lt)
    obtain ⟨t, _, _, ht⟩ := refineChain s
    exact t.isHeredityStep_of_covBy h
      (ht I (by simpa [s] using s.head_mem)) (ht J (by simpa [s] using s.last_mem))
  · intro step s
    obtain ⟨t, i, hi, h₀, h₁⟩ := s.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
    refine ⟨t.map ⟨Subtype.val, fun h ↦ step _ _ h⟩, ?_, ?_, ?_⟩
    · rw [RelSeries.head_map, h₀]
      exact Idempotents.val_bot
    · rw [RelSeries.last_map, h₁]
      exact Idempotents.val_top
    · rintro I ⟨k, rfl⟩
      exact ⟨i k, congrArg Subtype.val (congrFun hi k)⟩

open TauCeti

/-- Every finite strict chain of idempotent ideals of a left perfect ring
extends to a full heredity chain if and only if, in every quotient by an
idempotent ideal, each primitive idempotent generates a left heredity ideal. -/
theorem forall_exists_hereditySeries_iff_isLeftHeredity_span_of_isPrimitiveIdempotent
    (A : Type*) [Ring A] [IsLeftPerfectRing A] :
    (∀ s : LTSeries (Idempotents A), ∃ t : HereditySeries A,
      t.head = ⊥ ∧ t.last = ⊤ ∧ ∀ I : Idempotents A, I ∈ s → I.val ∈ t) ↔
    ∀ (I : Idempotents A) (e : A ⧸ I.val),
      IsPrimitiveIdempotent e → (span {e}).IsLeftHeredity := by
  rw [forall_exists_hereditySeries_iff_forall_covBy]
  constructor
  · intro step I e he
    let K : Idempotents (A ⧸ I.val) := ⟨span {e}, he.isIdempotentElem.asIdeal_span_mul_self⟩
    have hK : IsAtom K :=
      Idempotents.isAtom_iff_exists_isPrimitiveIdempotent_span_eq.mpr ⟨e, he, rfl⟩
    have h := Set.Ici.isAtom_iff.mp ((I.quotientOrderIso.isAtom_iff K).mpr hK)
    have hs := (step _ _ h).isLeftHeredity_map_mk
    rw [← Idempotents.quotientOrderIso_symm_apply I (I.quotientOrderIso K),
      OrderIso.symm_apply_apply] at hs
    exact hs
  · intro primitive I J h
    obtain ⟨e, he, heq⟩ :=
      (Idempotents.covBy_iff_exists_isPrimitiveIdempotent_span_eq h.lt.le).mp h
    exact isHeredityStep_iff.mpr ⟨h.lt, heq ▸ primitive I e he⟩

end TwoSidedIdeal
