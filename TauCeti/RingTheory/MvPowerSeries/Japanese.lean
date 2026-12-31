/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Japanese
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

import Mathlib.Analysis.Normed.Field.WithAbs
import TauCeti.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.SpecificLimits.MonomialWeight
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Japanese

/-!
# Power series rings over a field are Japanese

The formal power series ring `k⟦X₁, …, Xₙ⟧` over an arbitrary field `k` is a Japanese (N-2) domain:
its integral closure in every finite extension of its fraction field, inseparable extensions
included, is a finite module. It is a ring of restricted power series, for the trivial absolute
value on `k` and any polyradius `c` with `0 < cᵢ < 1`: the coefficients have norm at most one, and
the monomial weights `∏ cᵢ ^ tᵢ` tend to zero. So the statement is a case of
`TauCeti.MvPowerSeries.isJapanese_isRestricted_subring`.

Through Noether normalization, this gives the finiteness of normalization for complete Noetherian
local rings containing a field.

## Main results

* `TauCeti.MvPowerSeries.isJapanese`: `k⟦X₁, …, Xₙ⟧` is Japanese.

## References

* [Stacks Project, Lemma 10.162.8 (032W)](https://stacks.math.columbia.edu/tag/032W), whose proof
  treats this ring by induction on the number of variables instead.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

/-- The ring of formal power series in finitely many variables over a field is Japanese. -/
instance isJapanese (σ k : Type*) [Finite σ] [Field k] : Ring.IsJapanese (MvPowerSeries σ k) := by
  classical
  -- Work over the copy `K` of `k` normed by the trivial absolute value, which is complete.
  let v : AbsoluteValue k ℝ := .trivial
  let K := WithAbs v
  -- For a polyradius `c` with `0 < c i < 1`, every power series is restricted.
  obtain ⟨c, hc⟩ : ∃ c : σ → ℝ, ∀ i, 0 < c i ∧ c i < 1 := ⟨fun _ ↦ 1 / 2, by norm_num⟩
  have (i : σ) : Fact (0 < c i) := ⟨(hc i).1⟩
  have hprod (t : σ →₀ ℕ) : 0 ≤ t.prod (c · ^ ·) :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i).1.le _
  have htop : IsRestricted.subring (R := K) c = ⊤ := top_unique fun f _ ↦
    squeeze_zero (fun t ↦ mul_nonneg (norm_nonneg _) (hprod t))
      (fun t ↦ mul_le_of_le_one_left (hprod t) (WithAbs.norm_trivial_le_one _))
      (Finsupp.tendsto_prod_pow_cofinite_nhds_zero (fun i ↦ (hc i).1.le) fun i ↦ (hc i).2)
  have := isJapanese_isRestricted_subring (σ := σ) (K := K) (c := c)
  have : Ring.IsJapanese (MvPowerSeries σ K) :=
    ((RingEquiv.subringCongr htop).trans Subring.topEquiv).isJapanese
  -- Transport the property back to `k`, coefficientwise.
  let e : K ≃+* k := WithAbs.equiv v
  exact (RingEquiv.ofRingHom (map (σ := σ) e.toRingHom) (map e.symm.toRingHom)
    (by ext; simp) (by ext; simp)).isJapanese

end TauCeti.MvPowerSeries
