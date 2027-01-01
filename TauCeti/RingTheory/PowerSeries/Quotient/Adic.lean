/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Pair
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Quotient.DiscreteValuationRing
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.PrimePair

/-!
# Two adic filtrations on a power series quotient

For a series `f` over a commutative ring `A`, regularity of its constant coefficient implies
`X`-adic completeness and separatedness of `A⟦X⟧ / (f)`. If `p` is regular modulo that coefficient,
the powers of the class of `X` generate `p`-saturated ideals. If `[p, constantCoeff f]` is
weakly regular, `p`-adic completeness of `A` passes to the quotient and its truncations.

These results apply in particular to `ξ - pX` over a non-Noetherian ring of Witt vectors, where
one needs both filtrations before mapping the quotient into a period ring.
-/

public section

open Ideal RingTheory.Sequence

namespace PowerSeries

variable {A : Type*} [CommRing A] {f : A⟦X⟧} {p ξ : A}

/-- A series with regular constant coefficient forms a weakly regular pair with `X`. -/
theorem isWeaklyRegular_X_of_constantCoeff (hf : IsSMulRegular A (constantCoeff f)) :
    IsWeaklyRegular A⟦X⟧ [X, f] := by
  refine isWeaklyRegular_pair_of_dvd_mul_left X_mul_injective fun g hg ↦ ?_
  rw [X_dvd_iff, map_mul] at hg
  exact X_dvd_iff.mpr (hf.right_eq_zero_of_smul hg)

/-- The quotient by a series with regular constant coefficient is complete and separated for
the image of the variable. -/
theorem isAdicComplete_quotient_mk_X (hf : IsSMulRegular A (constantCoeff f)) :
    IsAdicComplete (span {Ideal.Quotient.mk (span {f}) X}) (A⟦X⟧ ⧸ span {f}) := by
  have h := (isWeaklyRegular_X_of_constantCoeff hf).isAdicComplete_quotient_span_pow 1
  rwa [pow_one] at h

/-- A weakly regular pair `[constantCoeff f, p]` gives the pair `[X, p]` modulo `f`.
In particular the image of `p` is regular modulo every power of the image of `X`. -/
theorem isWeaklyRegular_mk_X_algebraMap (hf : constantCoeff f = ξ)
    (h : IsWeaklyRegular A [ξ, p]) :
    IsWeaklyRegular (A⟦X⟧ ⧸ span {f})
      [Ideal.Quotient.mk (span {f}) X, algebraMap A _ p] := by
  have hξ := (isWeaklyRegular_cons_iff A ξ [p]).mp h |>.1
  refine isWeaklyRegular_pair_of_dvd_mul_left ?_ fun g hg ↦ ?_
  · have hx := isWeaklyRegular_X_of_constantCoeff (f := f) (hf.symm ▸ hξ)
    have hr := hx.isSMulRegular_mk_quotient_span_pow 1
    rwa [pow_one] at hr
  · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, mk_X_dvd_mk_iff hf, map_mul,
      ← C_eq_algebraMap, constantCoeff_C] at hg
    rw [mk_X_dvd_mk_iff hf]
    have hr := h.mem_span_singleton_pow_of_pow_mul_mem 1 1 (x := constantCoeff g)
    rw [pow_one, pow_one] at hr
    exact hr hg

/-- If `[p, constantCoeff f]` is weakly regular in `A`, then `[C p, f]` is weakly regular
in `A⟦X⟧`. -/
theorem isWeaklyRegular_C_of_constantCoeff (hf : constantCoeff f = ξ)
    (h : IsWeaklyRegular A [p, ξ]) : IsWeaklyRegular A⟦X⟧ [C p, f] := by
  refine isWeaklyRegular_pair_of_dvd_mul_left
    (isSMulRegular_C_iff.mpr ((isWeaklyRegular_cons_iff A p [ξ]).mp h).1) fun g hg ↦ ?_
  rw [C_dvd_iff_map_mk_eq_zero, map_mul] at hg
  rw [C_dvd_iff_map_mk_eq_zero]
  have hξ : IsSMulRegular (A ⧸ span {p}) ξ := by
    have hr := h.isSMulRegular_quotient_pow_smul_top_left 1
    rwa [pow_one, smul_eq_mul, mul_top] at hr
  have hr : IsRegular (constantCoeff (map (Ideal.Quotient.mk (span {p})) f)) := by
    rw [constantCoeff_map, hf, ← isLeftRegular_iff_isRegular, isLeftRegular_iff,
      ← Ideal.Quotient.algebraMap_eq, isSMulRegular_algebraMap_iff]
    exact hξ
  exact (isRegular_of_isRegular_constantCoeff hr).left.isSMulRegular.right_eq_zero_of_smul hg

/-- Completeness for a regular coefficient passes to a power series quotient when the
constant term of the relation is regular modulo that coefficient. -/
theorem isAdicComplete_quotient_algebraMap (hf : constantCoeff f = ξ)
    [IsAdicComplete (span {p}) A] (h : IsWeaklyRegular A [p, ξ]) :
    IsAdicComplete (span {algebraMap A (A⟦X⟧ ⧸ span {f}) p}) (A⟦X⟧ ⧸ span {f}) := by
  have := isAdicComplete_span_C (r := p)
  have hr := (isWeaklyRegular_C_of_constantCoeff hf h).isAdicComplete_quotient_span_pow 1
  rwa [pow_one, C_eq_algebraMap, Ideal.Quotient.mk_algebraMap] at hr

/-- If `A` is `p`-adically complete and `[p, constantCoeff f]` is weakly regular, then
the quotient by `f` remains `p`-adically complete after truncation at any power of `X`. -/
theorem isAdicComplete_quotient_quotient_mk_X_pow_algebraMap (hf : constantCoeff f = ξ)
    [IsAdicComplete (span {p}) A] (h : IsWeaklyRegular A [p, ξ]) (n : ℕ) :
    IsAdicComplete (span {(Ideal.Quotient.mk (span {Ideal.Quotient.mk (span {f}) X ^ n})
      (algebraMap A (A⟦X⟧ ⧸ span {f}) p))})
      ((A⟦X⟧ ⧸ span {f}) ⧸ span {Ideal.Quotient.mk (span {f}) X ^ n}) := by
  have := isAdicComplete_quotient_algebraMap hf h
  have hs := h.swap_of_isHausdorff
  have hξ := (isWeaklyRegular_cons_iff A ξ [p]).mp hs |>.1
  have := isAdicComplete_quotient_mk_X (f := f) (hf.symm ▸ hξ)
  have ht := (isWeaklyRegular_mk_X_algebraMap hf hs).swap_of_isHausdorff
  exact ht.isAdicComplete_quotient_span_pow n

end PowerSeries
