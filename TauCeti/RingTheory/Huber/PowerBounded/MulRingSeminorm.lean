/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.RingTheory.Huber.PowerBounded

/-!
# Continuous multiplicative seminorms on power-bounded elements

A continuous multiplicative seminorm on a topological ring that does not vanish at some
topologically nilpotent element is at most one on every power-bounded element. The ring need not be
commutative.

## Main results

* `Continuous.apply_le_one_of_isPowerBounded`: this bound, for every type of multiplicative ring
  seminorms (`MulRingSeminormClass`). It is the analogue for real-valued seminorms of
  `Valuation.IsContinuous.le_one_of_isPowerBounded`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.41, for the
  corresponding statement on valuations.
-/

public section

namespace Continuous

open TauCeti.Huber Topology

variable {A F : Type*} [Ring A] [TopologicalSpace A] [FunLike F A ℝ] [MulRingSeminormClass F A ℝ]

/-- A continuous multiplicative seminorm that is nonzero at some topologically nilpotent element is
at most one on every power-bounded element. -/
theorem apply_le_one_of_isPowerBounded {p : F} (hp : Continuous p) {b : A}
    (hb : IsTopologicallyNilpotent b) (hb0 : p b ≠ 0) {a : A} (ha : IsPowerBounded a) :
    p a ≤ 1 := by
  have hU : {x | p x < 1} ∈ 𝓝 (0 : A) :=
    (isOpen_lt hp continuous_const).mem_nhds (by simp)
  obtain ⟨m, hm⟩ := (isPowerBounded_iff.1 ha).exists_pow_mul_subset hb hU
  have hpos : 0 < p (b ^ m) := by
    rw [map_pow p]
    exact pow_pos ((apply_nonneg p b).lt_of_ne' hb0) m
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p (b ^ m))⁻¹ h
  have hlt : p (b ^ m * a ^ n) < 1 := hm (Set.mul_mem_mul rfl ⟨n, rfl⟩)
  rw [map_mul, map_pow p a] at hlt
  rw [inv_lt_iff_one_lt_mul₀' hpos] at hn
  exact hn.not_gt hlt

end Continuous
