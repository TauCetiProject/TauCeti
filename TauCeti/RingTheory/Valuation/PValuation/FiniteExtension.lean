/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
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

In particular `W` has the same p-rank `d` as `V` when `i = r = 1`. This holds if
`[Γ_L : Γ_K] = [L : K]`, which forces `r = 1` by the fundamental inequality, and every value of `W`
in `[|p|, 1)` is the value of an element of `K`, which forces `i = 1` since `|p| ≤ |ϖ|`.

## Main results

* `TauCeti.IsPValuation.exists_isPValuation_mul_of_comap_eq`: a prolongation of a p-valuation of
  p-rank `d` to a finite extension `L / K` is a p-valuation of p-rank `d · n` for some
  `0 < n ≤ [L : K]`.
* `TauCeti.IsPValuation.of_comap_eq_of_ramificationIdx_eq_finrank`: if `[Γ_L : Γ_K] = [L : K]`
  and every value of `W` in `[|p|, 1)` is the value of an element of `K`, then `W` is a
  p-valuation of the same p-rank `d`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Lemma 2.7.
-/

public section

open IsLocalRing Module

namespace TauCeti.IsPValuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

/-- The common core of the results below. For a prolongation `W` of a p-valuation `V` of p-rank `d`
to a finite extension `L / K`, there is `ϖ ∈ K` whose value is the greatest value of `K` strictly
below `1`, and `W` is a p-valuation of p-rank `d * (i * r)`, where `i` is the number of values of
`W` in `[|ϖ|, 1)` and `r > 0` satisfies `[Γ_L : Γ_K] · r ≤ [L : K]` (`r` is the residue degree). -/
private theorem exists_isPValuation_mul_ncard_mul (h : IsPValuation p d V) [FiniteDimensional K L]
    (hW : W.comap (algebraMap K L) = V) :
    ∃ ϖ : K, ϖ ≠ 0 ∧ W.valuation (algebraMap K L ϖ) < 1 ∧
      (∀ x : K, W.valuation (algebraMap K L x) < 1 →
        W.valuation (algebraMap K L x) ≤ W.valuation (algebraMap K L ϖ)) ∧
      ∃ r, 0 < r ∧ W.valuation.ramificationIdx K * r ≤ finrank K L ∧
        IsPValuation p
          (d * ((Set.range W.valuation ∩ Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard * r))
          W := by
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
  -- The initial ramification index `i` is finite.
  have hSϖ := Valuation.finite_range_inter_Ico_of_isFiniteRelIndex hϖ0 hgap
  have := h.finite_quotient
  have hSp := Valuation.finite_range_inter_Ico_of_finite_quotient
    (W.valuation.comap (algebraMap K L)) (a := (p : _))
  have hp0 : ((p : (W.valuation.comap (algebraMap K L)).valuationSubring)) ≠ 0 := by
    exact_mod_cast h.prime.ne_zero
  have hcard := Valuation.natCard_quotient_span_singleton_eq_natCard_comap_pow hϖ.symm hSϖ hp0 hSp
    (b := (p : W.valuation.valuationSubring)) (by norm_cast) Module.natCard_eq_pow_finrank
  -- The residue degree `r` is positive and satisfies the fundamental inequality.
  have hr := finrank_pos (R := ResidueField (W.valuation.comap (algebraMap K L)).valuationSubring)
    (M := ResidueField W.valuation.valuationSubring)
  have hle := Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank
    (W.valuation.comap (algebraMap K L)) W.valuation
  generalize finrank (ResidueField (W.valuation.comap (algebraMap K L)).valuationSubring)
    (ResidueField W.valuation.valuationSubring) = r at hcard hr hle
  refine ⟨ϖ, hϖ0, hϖ1, hgap, r, hr, hle, ?_⟩
  have hi : 0 < (Set.range W.valuation ∩ Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard :=
    (Set.ncard_pos hSϖ).mpr ⟨_, ⟨_, rfl⟩, le_rfl, hϖ1⟩
  have hW' : IsPValuation p (d * ((Set.range W.valuation ∩
      Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard * r)) W.valuation.valuationSubring :=
    ⟨h.prime, charZero_of_injective_algebraMap (algebraMap K L).injective,
      Nat.mul_pos h.rank_pos (Nat.mul_pos hi hr), by rw [hcard, h.card_quotient, ← pow_mul]⟩
  rwa [ValuationSubring.valuationSubring_valuation] at hW'

/-- **p-valuations in finite extensions** (Prestel–Roquette, Lemma 2.7). If `V` is a p-valuation of
p-rank `d` on `K`, `L / K` is a finite extension, and `W` is a valuation subring of `L` with
`W.comap (algebraMap K L) = V`, then `W` is a p-valuation of p-rank `d * n` for some natural number
`n` with `0 < n ≤ [L : K]`. -/
theorem exists_isPValuation_mul_of_comap_eq (h : IsPValuation p d V) [FiniteDimensional K L]
    (hW : W.comap (algebraMap K L) = V) :
    ∃ n, 0 < n ∧ n ≤ finrank K L ∧ IsPValuation p (d * n) W := by
  obtain ⟨ϖ, hϖ0, -, hgap, r, -, hle, hW'⟩ := exists_isPValuation_mul_ncard_mul h hW
  -- `n = i * r ≤ [Γ_L : Γ_K] * r`, for the initial ramification index `i ≤ [Γ_L : Γ_K]`.
  exact ⟨_, Nat.pos_of_mul_pos_left hW'.rank_pos,
    (Nat.mul_le_mul_right r (Valuation.ncard_range_inter_Ico_le_ramificationIdx hϖ0 hgap)).trans
      hle, hW'⟩

/-- **Extensions of the same p-rank.** Let `V` be a p-valuation of p-rank `d` on `K`, `L / K` a
finite extension, and `W` a valuation subring of `L` with `W.comap (algebraMap K L) = V`. If the
value group of `K` has index `[L : K]` in that of `W`, and every value of `W` in `[|p|, 1)` is the
value of an element of `K`, then `W` is a p-valuation of the same p-rank `d`. -/
theorem of_comap_eq_of_ramificationIdx_eq_finrank (h : IsPValuation p d V)
    [FiniteDimensional K L] (hW : W.comap (algebraMap K L) = V)
    (hram : W.valuation.ramificationIdx K = finrank K L)
    (hval : ∀ z : L, W.valuation (p : L) ≤ W.valuation z → W.valuation z < 1 →
      ∃ c : K, W.valuation (algebraMap K L c) = W.valuation z) :
    IsPValuation p d W := by
  obtain ⟨ϖ, -, hϖ1, hgap, r, hr, hle, hW'⟩ := exists_isPValuation_mul_ncard_mul h hW
  -- The fundamental inequality `[L : K] · r ≤ [L : K]` forces the residue degree `r = 1`.
  rw [hram] at hle
  have hr1 : r = 1 := le_antisymm ((mul_le_iff_le_one_right finrank_pos).mp hle) hr
  -- `p` lies in the maximal ideal of `V`, so `|p| ≤ |ϖ|`.
  have hpϖ : W.valuation (p : L) ≤ W.valuation (algebraMap K L ϖ) := by
    simpa using hgap p (by simpa using hW'.valuation_natCast_lt_one)
  -- The only value of `W` in `[|ϖ|, 1)` is `|ϖ|`.
  have hi : (Set.range W.valuation ∩ Set.Ico (W.valuation (algebraMap K L ϖ)) 1).ncard = 1 := by
    refine Set.ncard_eq_one.mpr ⟨_, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨⟨_, rfl⟩, le_rfl, hϖ1⟩, ?_⟩⟩
    rintro _ ⟨⟨z, rfl⟩, hz1, hz2⟩
    obtain ⟨c, hc⟩ := hval z (hpϖ.trans hz1) hz2
    rw [← hc] at hz1 hz2 ⊢
    exact le_antisymm (hgap c hz2) hz1
  rwa [hi, hr1, mul_one, mul_one] at hW'

end TauCeti.IsPValuation
