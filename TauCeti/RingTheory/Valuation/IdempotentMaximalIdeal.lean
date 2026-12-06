/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Nakayama

/-!
# Idempotent maximal ideals of valuation rings

The maximal ideal `𝔪` of a valuation ring is idempotent if it is not finitely generated; more
precisely, every element of `𝔪` factors as a single product `s * k` with `s, k ∈ 𝔪`
(`TauCeti.ValuationRing.exists_mul_eq_of_mem_maximalIdeal`). Conversely, a nonzero idempotent
maximal ideal cannot be finitely generated. This is the algebraic input for almost mathematics over
nondiscrete valuation rings; no rank or completeness assumption is needed.

All results are stated for a nontrivial commutative ring in which any two elements are comparable
by divisibility (a `PreValuationRing`); valuation domains are the main example. They need no domain
assumption, so they also cover such rings with zero divisors.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, §2.1, Example 2.1.2(i).
* P. Scholze, *Perfectoid spaces*, §4, Lemma 4.2 and its proof.
* `grh-lean`, https://github.com/lsernau/grh-lean (at commit `647eeedb4f0a`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.MaxIdealFlat.exists_smul_eq`).
-/

public section

open IsLocalRing

namespace TauCeti.ValuationRing

variable {V : Type*} [CommRing V] [Nontrivial V] [PreValuationRing V]

/-- In a nontrivial commutative ring in which any two elements are comparable by divisibility,
if the maximal ideal `𝔪` is not finitely generated then every element of `𝔪` factors as a single
product `s * k` with `s, k ∈ 𝔪`. -/
theorem exists_mul_eq_of_mem_maximalIdeal (hfg : ¬ (maximalIdeal V).FG)
    {m : V} (hm : m ∈ maximalIdeal V) :
    ∃ s ∈ maximalIdeal V, ∃ k ∈ maximalIdeal V, s * k = m := by
  -- Some `k ∈ 𝔪` is not a multiple of `m`, since otherwise `𝔪 = (m)` would be finitely generated.
  obtain ⟨k, hk, hmk⟩ : ∃ k ∈ maximalIdeal V, ¬ m ∣ k := by
    by_contra! h
    have heq : Ideal.span {m} = maximalIdeal V := le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      fun y hy ↦ Ideal.mem_span_singleton.mpr (h y hy)
    exact hfg (heq ▸ Submodule.fg_span_singleton m)
  obtain ⟨s, rfl⟩ := (_root_.ValuationRing.dvd_total m k).resolve_left hmk
  -- The cofactor `s` is not a unit, since otherwise `m = k * s` would divide `k`.
  have hs : s ∈ maximalIdeal V := by
    by_contra hs_unit
    exact hmk ((notMem_maximalIdeal.mp hs_unit).mul_right_dvd.mpr dvd_rfl)
  exact ⟨s, hs, k, hk, mul_comm s k⟩

/-- The maximal ideal of a nontrivial commutative ring in which any two elements are comparable by
divisibility, such as a valuation ring, is idempotent when it is not finitely generated. -/
theorem isIdempotentElem_maximalIdeal_of_not_fg (hfg : ¬ (maximalIdeal V).FG) :
    IsIdempotentElem (maximalIdeal V) :=
  le_antisymm Ideal.mul_le_left fun x hx ↦ by
    obtain ⟨s, hs, k, hk, rfl⟩ := exists_mul_eq_of_mem_maximalIdeal hfg hx
    exact Ideal.mul_mem_mul hs hk

/-- A nonzero maximal ideal of a nontrivial commutative ring in which any two elements are
comparable by divisibility, such as a valuation ring, is idempotent exactly when it is not finitely
generated. The nonzero assumption excludes the maximal ideal of a field. -/
theorem isIdempotentElem_maximalIdeal_iff (hne : maximalIdeal V ≠ ⊥) :
    IsIdempotentElem (maximalIdeal V) ↔ ¬ (maximalIdeal V).FG := by
  refine ⟨fun hi hfg ↦ hne ?_, isIdempotentElem_maximalIdeal_of_not_fg⟩
  -- Nakayama's lemma: a finitely generated `m` with `m = m • m` vanishes.
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hfg (by rw [smul_eq_mul, hi.eq])
    (ringJacobson_eq_maximalIdeal V).ge

end TauCeti.ValuationRing
