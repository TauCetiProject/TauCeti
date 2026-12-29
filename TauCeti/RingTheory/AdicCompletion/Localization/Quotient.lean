/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.Regular.Pair

/-!
# Separatedness of a lattice in a quotient of a localization

Let `(a, b)` be a weakly regular pair on a ring `R` and `L = R[1/a]`. Then `R ⧸ (b ^ n)` embeds in
`L ⧸ (b ^ n)`. If `R` is `a`-adically complete, so is `R ⧸ (b ^ n)`, and hence its image in
`L ⧸ (b ^ n)` is `a`-adically separated, together with all its multiples by powers of `1 / a`.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.algebraMap_mem_span_pow_iff`: divisibility by `b ^ n` in
  `R[1/a]` of an element of `R` can be tested in `R`.
* `RingTheory.Sequence.IsWeaklyRegular.eq_zero_of_forall_exists_pow_mul_eq`: the separatedness.
-/

public section

open Ideal

namespace RingTheory.Sequence.IsWeaklyRegular

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] {a b : R}
  [IsLocalization.Away a L] (h : IsWeaklyRegular R [a, b]) {n : ℕ}

include h

/-- If `(a, b)` is a weakly regular pair, an element of `R` is divisible by `b ^ n` in `R[1/a]` if
and only if it is so in `R`. -/
theorem algebraMap_mem_span_pow_iff {r : R} :
    algebraMap R L r ∈ span {algebraMap R L b ^ n} ↔ r ∈ span {b ^ n} := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ by
    simpa [map_span, Set.image_singleton] using mem_map_of_mem (algebraMap R L) hr⟩
  have hr' : algebraMap R L r ∈ (span {b ^ n}).map (algebraMap R L) := by
    rwa [map_span, Set.image_singleton, map_pow]
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a) L _ _).mp hr'
  refine Ideal.Quotient.eq_zero_iff_mem.mp <|
    ((h.isSMulRegular_mk_quotient_span_pow n).pow k).right_eq_zero_of_smul ?_
  rw [smul_eq_mul, ← map_pow, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hk

/-- Let `(a, b)` be a weakly regular pair on an `a`-adically complete ring `R`. An element `u` of
`R[1/a] ⧸ (b ^ n)` is zero if some multiple `a ^ m u` is divisible by every power of `a` in the image
of `R`. -/
theorem eq_zero_of_forall_exists_pow_mul_eq [IsAdicComplete (span {a}) R] {K : Ideal L}
    (hK : K = span {algebraMap R L b ^ n}) {m : ℕ} {u : L ⧸ K}
    (hu : ∀ k : ℕ, ∃ r : R, Ideal.Quotient.mk K (algebraMap R L a) ^ m * u =
      Ideal.Quotient.mk K (algebraMap R L a) ^ k * Ideal.Quotient.mk K (algebraMap R L r)) :
    u = 0 := by
  subst hK
  have ha : IsUnit (Ideal.Quotient.mk (span {algebraMap R L b ^ n}) (algebraMap R L a)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := L) a).map _
  obtain ⟨r, hr⟩ := hu 0
  rw [pow_zero, one_mul] at hr
  have hr0 : Ideal.Quotient.mk (span {b ^ n}) r = 0 := by
    have := h.isAdicComplete_quotient_span_pow n
    refine IsHausdorff.eq_zero_of_forall_pow_dvd (Ideal.Quotient.mk (span {b ^ n}) a) fun k ↦ ?_
    obtain ⟨s, hs⟩ := hu k
    refine ⟨Ideal.Quotient.mk _ s, ?_⟩
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq, ← h.algebraMap_mem_span_pow_iff (L := L),
      map_sub, ← Ideal.Quotient.eq, ← hr, hs, map_mul, map_pow, map_mul, map_pow]
  refine (ha.pow m).mul_right_eq_zero.mp ?_
  rw [hr, Ideal.Quotient.eq_zero_iff_mem, h.algebraMap_mem_span_pow_iff]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hr0

end RingTheory.Sequence.IsWeaklyRegular
