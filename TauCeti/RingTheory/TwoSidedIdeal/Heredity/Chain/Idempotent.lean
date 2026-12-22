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

Every ideal in a chain starting at zero is idempotent. For a semilocal ring
each successive layer has a single nonzero idempotent generator in the
corresponding quotient. The corner and its multiplication map give a test
for a proposed list of layers and a recursive criterion for the whole ring.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4, pp. 164–167.
-/

public section

namespace TwoSidedIdeal

open TauCeti

variable {A : Type*} [Ring A] {I J K : TwoSidedIdeal A}
  {l : List (TwoSidedIdeal A)}

/-- Idempotence propagates along the whole chain. -/
theorem IsHeredityChain.asIdeal_mul_self (h : IsHeredityChain I J l)
    (hi : I.asIdeal * I.asIdeal = I.asIdeal) : J.asIdeal * J.asIdeal = J.asIdeal := by
  refine List.IsChain.induction (fun K : TwoSidedIdeal A ↦ K.asIdeal * K.asIdeal = K.asIdeal)
    _ (isHeredityChain_iff.mp h).1 ?_ (fun _ ↦ hi) J h.end_mem
  intro U V e hu
  obtain ⟨hlt, hh⟩ := isHeredityStep_iff.mp e
  exact asIdeal_mul_self_of_map_mk hlt.le hu hh.idempotent

/-- In particular, every term of a heredity chain starting at zero is idempotent. -/
theorem IsHeredityChain.asIdeal_mul_self_of_mem (h : IsHeredityChain ⊥ J l)
    (hk : K ∈ (⊥ :: l)) : K.asIdeal * K.asIdeal = K.asIdeal := by
  obtain ⟨_, _, _, ha, _⟩ := h.split_of_mem hk
  exact ha.asIdeal_mul_self isLeftHeredity_bot.idempotent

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

/-- Check the idempotent criterion at precisely the adjacent pairs, including
the first step from the prescribed starting ideal. -/
theorem isHeredityChain_iff_forall_isIdempotentElem :
    IsHeredityChain I J l ↔ (I :: l).getLast? = some J ∧
      ∀ ⦃U V : TwoSidedIdeal A⦄ ⦃a b⦄, I :: l = a ++ U :: V :: b →
        U < V ∧ ∃ (e : A ⧸ U) (he : IsIdempotentElem e), e ≠ 0 ∧
          span {e} = V.map (Quotient.mk U) ∧ IsSemisimpleRing he.Corner ∧
            Function.Bijective he.idealMul := by
  rw [← List.isChain_iff_forall_rel_of_append_cons_cons, and_comm]
  apply isHeredityChain_iff_isChain_of_step_iff
  intro U V hu
  have : IsSemilocalRing (A ⧸ I.asIdeal) := ‹IsSemilocalRing (A ⧸ I)›
  have hle := asIdeal_le_asIdeal.mpr hu
  have : IsSemilocalRing (A ⧸ U) :=
    (Ideal.Quotient.factor hle).isSemilocalRing_of_surjective (Ideal.Quotient.factor_surjective hle)
  exact isHeredityStep_iff_exists_isIdempotentElem

end Semilocal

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
