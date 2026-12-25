/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import TauCeti.Topology.Order.Cadlag.Modulus
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# The càdlàg modulus through test functions

Let `f : ℝ≥0 → E` be a right-continuous function with values in a set `K`. We bound its càdlàg
modulus `w'(f, δ, T)` (`TauCeti.cadlagModulus`) when the compositions `g ∘ f` with suitable test
functions `g` on `E` have small modulus.

* `IsRightContinuous.cadlagModulus_le_of_comp`: a criterion for an arbitrary family of test
  functions, with values in arbitrary spaces.
* `IsCompact.exists_finset_cadlagModulus_lt`: if `K` is compact and `H` is a set of real functions
  that approximates every bounded continuous function uniformly on compact sets, then for each
  `ε > 0` there are finitely many `h ∈ H` such that `w'(f, δ, T) < ε` as soon as
  `w'(h ∘ f, δ', T') < 1` for these `h`, where `T > 0`, `2 δ < δ'` and `T + 2 δ' ≤ T'`.

It is not enough that the test functions separate the points of `K`. The function
`f = (1_{[1, ∞)}, 1_{[1 + h, ∞)})` with values in `ℝ × ℝ` makes two jumps within time `h`, but each
of its coordinates makes only one. What is needed is that, for each `x ∈ K`, a single test function
tells `x` apart from all the points of `K` that are far from `x`: it then sees both the move of `f`
to `x` and the next move away from `x`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, proof of Theorem 9.1, p. 142, for the use of test functions that approximate truncated
  distances to the points of a finite net.
-/

public section

open Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {E : Type*} [PseudoEMetricSpace E] {K : Set E} {δ δ' T T' : ℝ≥0}

/-- **Test functions bound the càdlàg modulus.** Let `f` be right-continuous, with values in `K`
before `T'`. Suppose that for each `x ∈ K` a single `g i` has the property that every `y ∈ K` with
`g i y` within `b` of `g i x` is within `c` of `x`. If `w'(g i ∘ f, δ', T') < b` for every `i`, then
`w'(f, δ, T) ≤ 4 c` whenever `T > 0`, `2 δ < δ'` and `T + 2 δ' ≤ T'`. The family of the `g i` may be
infinite, and they need not be continuous. -/
theorem _root_.IsRightContinuous.cadlagModulus_le_of_comp {f : ℝ≥0 → E} (hf : IsRightContinuous f)
    {ι : Type*} {F : ι → Type*} [∀ i, PseudoEMetricSpace (F i)] {g : ∀ i, E → F i} {b c : ℝ≥0∞}
    (hT : 0 < T) (hδ : 2 * δ < δ') (hT' : T + 2 * δ' ≤ T') (hK : ∀ t < T', f t ∈ K)
    (hg : ∀ x ∈ K, ∃ i, ∀ y ∈ K, edist (g i y) (g i x) < b → edist y x ≤ c)
    (hmod : ∀ i, cadlagModulus (g i ∘ f) δ' T' < b) : cadlagModulus f δ T ≤ 4 * c := by
  -- Every time `t < T'` lies in an interval longer than `δ'` with values close to `f t`.
  have key {t : ℝ≥0} (ht : t < T') : ∃ u v, u + δ' < v ∧ t ∈ Ico u v ∧
      ∀ s ∈ Ico u v, s < T' → edist (f s) (f t) ≤ c := by
    obtain ⟨i, hi⟩ := hg (f t) (hK t ht)
    obtain ⟨u, v, huv, htuv, h⟩ := exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt (hmod i) ht
    exact ⟨u, v, huv, htuv, fun s hs hsT ↦ hi (f s) (hK s hsT) (h s hs)⟩
  refine hf.cadlagModulus_le_of_edist_le_or_edist_le (η := δ' / 2) hT (by linarith)
    (fun t ht ↦ ?_) fun r s t hr hrs hst htr ↦ ?_
  · obtain ⟨u, v, huv, h0uv, h⟩ := key (hT.trans_le (le_self_add.trans hT'))
    rw [edist_comm]
    refine h t ⟨h0uv.1.trans zero_le, ?_⟩ ?_ <;> linarith [zero_le (a := u)]
  · have htT' : t < T' := by linarith
    obtain ⟨u, v, huv, hsuv, h⟩ := key (hst.trans_lt htT')
    rcases le_total u r with hur | hru
    · exact .inl (h r ⟨hur, hrs.trans_lt hsuv.2⟩ (by linarith))
    · refine .inr ?_
      rw [edist_comm]
      exact h t ⟨hsuv.1.trans hst, by linarith⟩ htT'

/-- **Finitely many test functions bound the càdlàg modulus on a compact set.** Let `K` be compact
and let `H` be a set of real functions that approximates every bounded continuous function uniformly
on compact sets. For every `ε > 0` there is a finite subset `F` of `H` such that a right-continuous
function `f` with values in `K` before `T'` satisfies `w'(f, δ, T) < ε` as soon as
`w'(h ∘ f, δ', T') < 1` for every `h ∈ F`, where `T > 0`, `2 δ < δ'` and `T + 2 δ' ≤ T'`. The set
`F` does not depend on `f`, on `δ` and `δ'`, nor on `T` and `T'`. -/
theorem _root_.IsCompact.exists_finset_cadlagModulus_lt (hK : IsCompact K) {H : Set (E → ℝ)}
    (hH : ∀ f : E →ᵇ ℝ, ⇑f ∈ closureOnCompacts H) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Finset (E → ℝ), ↑F ⊆ H ∧ ∀ (f : ℝ≥0 → E) (δ δ' T T' : ℝ≥0), IsRightContinuous f →
      0 < T → 2 * δ < δ' → T + 2 * δ' ≤ T' → (∀ t < T', f t ∈ K) →
      (∀ h ∈ F, cadlagModulus (h ∘ f) δ' T' < 1) → cadlagModulus f δ T < ε := by
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨F, hFH, hF⟩ := hK.exists_finset_forall_dist_lt_imp_mem hH
    (edist_mem_uniformity (ENNReal.div_pos hr.ne' (ENNReal.ofNat_ne_top (n := 4))))
  refine ⟨F, hFH, fun f δ δ' T T' hf hT hδ hT' hfK hmod ↦ ?_⟩
  refine (hf.cadlagModulus_le_of_comp (g := fun h : F ↦ (h : E → ℝ)) (b := 1) hT hδ hT' hfK
    (fun x hx ↦ ?_) fun h ↦ hmod h h.property).trans_lt (ENNReal.mul_div_le.trans_lt hrε)
  obtain ⟨h, hhF, hh⟩ := hF x hx
  exact ⟨⟨h, hhF⟩, fun y hy hyx ↦ (hh y hy (by simpa [edist_dist] using hyx)).le⟩

end TauCeti
