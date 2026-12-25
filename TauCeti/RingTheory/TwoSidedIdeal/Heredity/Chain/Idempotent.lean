/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Recursion
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Corner
import TauCeti.RingTheory.TwoSidedIdeal.Idempotent

/-!
# Idempotents and heredity chains

Every ideal in a chain starting at an idempotent ideal is idempotent. For a semilocal ring
each successive layer has a single nonzero idempotent generator in the
corresponding quotient. The corner and its multiplication map give a test
for a proposed strict series and a recursive criterion for the whole ring.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4, pp. 164–167.
-/

public section

namespace TwoSidedIdeal

open TauCeti

variable {A : Type*} [Ring A] {I J K : TwoSidedIdeal A}

/-- Idempotence propagates along the whole chain. -/
theorem HereditySeries.asIdeal_mul_self (s : HereditySeries A)
    (hi : s.head.asIdeal * s.head.asIdeal = s.head.asIdeal) :
    s.last.asIdeal * s.last.asIdeal = s.last.asIdeal := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simpa using hi
  | snoc p x hx ih =>
    rw [RelSeries.head_snoc] at hi
    rw [RelSeries.last_snoc]
    exact asIdeal_mul_self_of_map_mk (IsHeredityStep.lt hx).le (ih hi)
      (IsHeredityStep.isLeftHeredity_map_mk hx).idempotent

/-- Every term is idempotent if the initial ideal is idempotent. For a chain
starting at zero, use `isLeftHeredity_bot.idempotent`. -/
theorem HereditySeries.asIdeal_mul_self_of_mem (s : HereditySeries A)
    (hi : s.head.asIdeal * s.head.asIdeal = s.head.asIdeal) (hk : K ∈ s) :
    K.asIdeal * K.asIdeal = K.asIdeal := by
  obtain ⟨i, rfl⟩ := hk
  rw [← s.last_take i]
  exact HereditySeries.asIdeal_mul_self (s.take i) (by rwa [RelSeries.head_take])

section Semilocal

variable [IsSemilocalRing (A ⧸ I)]

/-- Test a strict layer by its idempotent generator, its corner and the
multiplication map in the quotient by the preceding ideal. -/
theorem isHeredityStep_iff_exists_isIdempotentElem :
    IsHeredityStep I J ↔ I < J ∧
      ∃ (e : A ⧸ I) (he : IsIdempotentElem e), e ≠ 0 ∧ span {e} = J.map (Quotient.mk I) ∧
        IsSemisimpleRing he.Corner ∧ Function.Bijective he.idealMul := by
  rw [isHeredityStep_iff, isLeftHeredity_iff_exists_isIdempotentElem]
  refine and_congr_right fun h ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he, hs, hc⟩
    refine ⟨e, he, ?_, hs, hc⟩
    rintro rfl
    have hz : J.map (Quotient.mk I) ≤ ⊥ := by
      rw [← hs, span_le, Set.singleton_subset_iff]
      exact zero_mem _
    exact h.not_ge ((map_le_iff_le_comap.mp hz).trans_eq
      (Quotient.comap_mk_eq_iff_eq_bot.mpr rfl))
  · rintro ⟨e, he, _, hs, hc⟩
    exact ⟨e, he, hs, hc⟩

end Semilocal

/-- Test the adjacent layers of a strictly increasing series of ideals by
idempotents in their respective quotients. -/
theorem forall_isHeredityStep_iff_exists_isIdempotentElem (s : LTSeries (TwoSidedIdeal A))
    [IsSemilocalRing (A ⧸ s.head)] :
    (∀ i : Fin s.length, IsHeredityStep (s i.castSucc) (s i.succ)) ↔
      ∀ i : Fin s.length, ∃ (e : A ⧸ s i.castSucc) (he : IsIdempotentElem e), e ≠ 0 ∧
        span {e} = (s i.succ).map (Quotient.mk (s i.castSucc)) ∧ IsSemisimpleRing he.Corner ∧
          Function.Bijective he.idealMul := by
  refine forall_congr' fun i ↦ ?_
  have := Quotient.isSemilocalRing_of_le (s.head_le i.castSucc)
  rw [isHeredityStep_iff_exists_isIdempotentElem, and_iff_right (s.strictMono i.castSucc_lt_succ)]

variable [IsSemilocalRing A]

/-- Choose the first idempotent in the original ring and continue with a
heredity chain in its quotient. No splitting field is involved. -/
theorem _root_.TauCeti.hasHeredityChain_iff_exists_isIdempotentElem [Nontrivial A] :
    HasHeredityChain A ↔ ∃ (e : A) (he : IsIdempotentElem e), e ≠ 0 ∧
      IsSemisimpleRing he.Corner ∧ Function.Bijective he.idealMul ∧
        HasHeredityChain (A ⧸ span {e}) := by
  rw [hasHeredityChain_iff_exists_isLeftHeredity]
  constructor
  · rintro ⟨I, hi, hh, hq⟩
    obtain ⟨e, he, rfl, hc, hm⟩ := I.isLeftHeredity_iff_exists_isIdempotentElem.mp hh
    refine ⟨e, he, ?_, hc, hm, hq⟩
    rintro rfl
    exact hi (bot_unique (span_le.mpr (Set.singleton_subset_iff.mpr (zero_mem _))))
  · rintro ⟨e, he, hn, hc, hm, hq⟩
    refine ⟨span {e}, ?_, he.isLeftHeredity_span_iff.mpr ⟨hc, hm⟩, hq⟩
    intro hz
    have hmem : e ∈ span {e} := subset_span (Set.mem_singleton e)
    rw [hz, mem_bot] at hmem
    exact hn hmem

end TwoSidedIdeal
