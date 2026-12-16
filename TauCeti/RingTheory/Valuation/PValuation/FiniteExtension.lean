/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finiteness
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.QuotientCard
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# p-valuations in finite extensions

Let `V` be a p-valuation of p-rank `d` on a field `K`, let `L / K` be a finite extension, and let
`W` be a valuation subring of `L` prolonging `V`. Then `W` is again a p-valuation, of p-rank
`d · n` for some `1 ≤ n ≤ [L : K]`. No henselian or discreteness hypothesis is needed.

In Prestel–Roquette's notation `n = i · r`, where `r = [k_L : k_K]` is the residue degree and `i` is
the number of values of `W` in `[|ϖ|, 1)` for a prime element `ϖ` of `V`, Prestel–Roquette's initial
index `i[Γ_L : Γ_K]`. The values in `[|ϖ|, 1)` lie in distinct cosets of the value group of `K`
(`Valuation.ncard_range_inter_Ico_le_ramificationIdx`), so `i ≤ [Γ_L : Γ_K]`, and the fundamental
inequality `[Γ_L : Γ_K] · r ≤ [L : K]` bounds `i · r`. The formula `d_L = i · r · d_K` itself is
`Valuation.natCard_quotient_span_singleton_eq_natCard_comap_pow`.

## Main results

* `TauCeti.IsPValuation.exists_isPValuation_mul_of_comap_eq`: a prolongation of a p-valuation of
  p-rank `d` to a finite extension `L / K` is a p-valuation of p-rank `d · n` for some
  `0 < n ≤ [L : K]`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Lemma 2.7.
-/

public section

open IsLocalRing Module

namespace TauCeti.IsPValuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

/-- **p-valuations in finite extensions** (Prestel–Roquette, Lemma 2.7). If `V` is a p-valuation of
p-rank `d` on `K`, `L / K` is a finite extension, and `W` is a valuation subring of `L` with
`W.comap (algebraMap K L) = V`, then `W` is a p-valuation of p-rank `d * n` for some natural number
`n` with `0 < n ≤ [L : K]`. -/
theorem exists_isPValuation_mul_of_comap_eq (h : IsPValuation p d V) [FiniteDimensional K L]
    (hW : W.comap (algebraMap K L) = V) :
    ∃ n, 0 < n ∧ n ≤ finrank K L ∧ IsPValuation p (d * n) W := by
  have hV : (W.valuation.comap (algebraMap K L)).valuationSubring = V := by
    rw [Valuation.valuationSubring_comap, ValuationSubring.valuationSubring_valuation, hW]
  subst hV
  have := h.charZero
  have := h.finite_residueField
  -- Work with the valuation `W.valuation` and its restriction `W.valuation.comap (algebraMap K L)`.
  have : (W.valuation.comap (algebraMap K L)).HasExtension W.valuation :=
    ⟨Valuation.IsEquiv.refl⟩
  obtain ⟨ϖ, hϖp, hϖ⟩ := h.exists_prime_span_eq_maximalIdeal
  have hϖ0 : (ϖ : K) ≠ 0 := by exact_mod_cast hϖp.ne_zero
  have hϖ1 : W.valuation (algebraMap K L ϖ) < 1 := by
    rw [← Valuation.comap_apply]
    exact Valuation.map_lt_one_of_maximalIdeal_eq_span _ hϖ.symm
  have hgap (x : K) (hx : W.valuation (algebraMap K L x) < 1) :
      W.valuation (algebraMap K L x) ≤ W.valuation (algebraMap K L ϖ) := by
    rw [← Valuation.comap_apply] at hx ⊢
    rw [← Valuation.comap_apply]
    exact Valuation.map_le_of_maximalIdeal_eq_span _ hϖ.symm hx
  -- The initial ramification index `i`, finite and positive.
  have hSϖ := Valuation.finite_range_inter_Ico_of_isFiniteRelIndex hϖ0 hgap
  have hi : 0 < (Set.range W.valuation ∩ Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard :=
    (Set.ncard_pos hSϖ).mpr ⟨_, ⟨_, rfl⟩, le_rfl, hϖ1⟩
  have := h.finite_quotient
  have hSp := Valuation.finite_range_inter_Ico_of_finite_quotient
    (W.valuation.comap (algebraMap K L)) (a := (p : _))
  have hp0 : ((p : (W.valuation.comap (algebraMap K L)).valuationSubring)) ≠ 0 := by
    exact_mod_cast h.prime.ne_zero
  have hcard := Valuation.natCard_quotient_span_singleton_eq_natCard_comap_pow hϖ.symm hSϖ hp0 hSp
    (b := (p : W.valuation.valuationSubring)) (by norm_cast) Module.natCard_eq_pow_finrank
  -- The bound `i * r ≤ [Γ_L : Γ_K] * r ≤ [L : K]`, with `r` the residue degree.
  have hle := (Nat.mul_le_mul_right _
    (Valuation.ncard_range_inter_Ico_le_ramificationIdx hϖ0 hgap)).trans
    (Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank
      (W.valuation.comap (algebraMap K L)) W.valuation)
  have hn := Nat.mul_pos hi (finrank_pos
    (R := ResidueField (W.valuation.comap (algebraMap K L)).valuationSubring)
    (M := ResidueField W.valuation.valuationSubring))
  generalize (Set.range W.valuation ∩ Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard *
    finrank (ResidueField (W.valuation.comap (algebraMap K L)).valuationSubring)
      (ResidueField W.valuation.valuationSubring) = n at hcard hle hn
  refine ⟨n, hn, hle, ?_⟩
  have hW' : IsPValuation p (d * n) W.valuation.valuationSubring :=
    ⟨h.prime, charZero_of_injective_algebraMap (algebraMap K L).injective,
      Nat.mul_pos h.rank_pos hn, by rw [hcard, h.card_quotient, ← pow_mul]⟩
  rwa [ValuationSubring.valuationSubring_valuation] at hW'

end TauCeti.IsPValuation
