/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integral functions on a punctured relative period disc

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`). The bounded ramified Witt vectors
are the functions that extend across the locus `π = 0` with all Gauss norms finite. This file
studies the closure of their image in `B_(0,r]`, the subring of *integral* functions, which is
written `(⊥ : Subalgebra Wᵇ (D r)).topologicalClosure`. In it, `π` is not inverted.

For a Laurent series without negative powers of the variable, the norm on a circle decreases with
the radius. Here the terms are `πⁱ [a]` with `i ≥ 0`, and the norm on the circle with exponent
`s ≤ r` is at most the power `s / r` of the norm on the circle with exponent `r`. So the outer
circle controls an integral function on the whole punctured disc. Consequently the integral
functions on the outer circle, that is, the elements of the closure of the bounded vectors in
`B_[r,r]`, extend to integral functions on the punctured disc.

## Main results

* `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_le_max_of_mem_topologicalClosure`: the
  bound for an integral function on an annulus in terms of its norm on the outer circle.
* `TauCeti.RamifiedWittVector.map_puncturedDiscToInterval_topologicalClosure_bot`: restriction to
  the outer circle maps the integral functions on the punctured disc onto those on the circle.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1, for the rings of integral functions.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set Filter Topology Uniformity

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (r : ℝ)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

variable {hpow hπ hc r}

/-- **The outer circle controls an integral function.** If `x` lies in the closure of the bounded
vectors in `B_(0,r]`, and `N` is its norm on the circle with exponent `t`, then its norm on the
annulus with exponents in `[s, t]` is at most `max (N ^ (s / t)) N`. -/
theorem norm_puncturedDiscToInterval_le_max_of_mem_topologicalClosure {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (htr : t ≤ r) {x : D r}
    (hx : x ∈ (⊥ : Subalgebra Wᵇ (D r)).topologicalClosure) :
    ‖puncturedDiscToInterval hs hst htr x‖ ≤
      max (‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr x‖ ^ (s / t))
        ‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr x‖ := by
  have ht := hs.trans_le hst
  have hclosed : IsClosed {x : D r | ‖puncturedDiscToInterval hs hst htr x‖ ≤
      max (‖puncturedDiscToInterval ht le_rfl htr x‖ ^ (s / t))
        ‖puncturedDiscToInterval ht le_rfl htr x‖} := by
    refine isClosed_le (by fun_prop) (.max ?_ (by fun_prop))
    exact .rpow_const (by fun_prop) fun _ ↦ .inr (by positivity)
  refine closure_minimal ?_ hclosed hx
  rintro x hx
  obtain ⟨w, rfl⟩ := Algebra.mem_bot.1 hx
  simp only [mem_ofPred_eq, AlgHom.commutes, norm_algebraMap_intervalRing, max_self]
  gcongr
  exact gaussNorm_le_rpow_div_of_exponent_le (apply_nonneg f) hc.1.le hc.2.le hs.le hst
    (hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ w.property hc.1.le hc.2.le ht.le)

/-- **Integral functions on the outer circle extend to the punctured disc.** Restriction to the
circle with exponent `r` maps the closure of the bounded vectors in `B_(0,r]` onto their closure in
`B_[r,r]`. -/
theorem map_puncturedDiscToInterval_topologicalClosure_bot (hr : 0 < r) :
    (⊥ : Subalgebra Wᵇ (D r)).topologicalClosure.map (puncturedDiscToInterval hr le_rfl le_rfl) =
      (⊥ : Subalgebra Wᵇ (IntervalRing hpow hπ hc hr hr)).topologicalClosure := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · exact (Subalgebra.map_topologicalClosure_le
      ⟨puncturedDiscToInterval hr le_rfl le_rfl, continuous_puncturedDiscToInterval ..⟩ _).trans_eq
        (congrArg Subalgebra.topologicalClosure (Algebra.map_bot _))
  obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 hy
  choose w hw using fun n ↦ Algebra.mem_bot.1 (hz n)
  obtain rfl := funext hw
  -- The bounded vectors `w n` form a Cauchy sequence on the punctured disc.
  have hcauchy : CauchySeq fun n ↦ algebraMap Wᵇ (D r) (w n) := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff,
      (hasBasis_nhds_zero_puncturedPeriodDiscRing hr).tendsto_right_iff]
    rintro ⟨⟨s, hs, hsr⟩, ε⟩ hε
    have h0 : Tendsto (fun p : ℕ × ℕ ↦
        ‖algebraMap Wᵇ (IntervalRing hpow hπ hc hr hr) (w p.2 - w p.1)‖) atTop (𝓝 0) := by
      have := cauchySeq_iff_tendsto.1 hzy.cauchySeq
      rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at this
      simpa [Function.comp_def] using this.norm
    have h1 : Tendsto (fun p : ℕ × ℕ ↦
        max (‖algebraMap Wᵇ (IntervalRing hpow hπ hc hr hr) (w p.2 - w p.1)‖ ^ (s / r))
          ‖algebraMap Wᵇ (IntervalRing hpow hπ hc hr hr) (w p.2 - w p.1)‖) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (div_pos hs hr).ne'] using
        (h0.rpow_const (p := s / r) (.inr (by positivity))).max h0
    filter_upwards [h1.eventually_lt_const hε] with p hp
    refine lt_of_le_of_lt ?_ hp
    have hmem : algebraMap Wᵇ (D r) (w p.2 - w p.1) ∈
        (⊥ : Subalgebra Wᵇ (D r)).topologicalClosure := Subalgebra.algebraMap_mem _ _
    simpa using norm_puncturedDiscToInterval_le_max_of_mem_topologicalClosure hs hsr le_rfl hmem
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, mem_closure_of_tendsto hx (.of_forall fun n ↦ Subalgebra.algebraMap_mem _ _), ?_⟩
  refine tendsto_nhds_unique
    (((continuous_puncturedDiscToInterval hr le_rfl le_rfl).tendsto x).comp hx) ?_
  simpa [Function.comp_def] using hzy

end TauCeti.RamifiedWittVector
