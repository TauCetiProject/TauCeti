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

Let `f : ℝ≥0 → E` be a function with values in a set `K`. We bound its càdlàg modulus `w'(f, δ, T)`
(`TauCeti.cadlagModulus`) when the compositions `g ∘ f` with suitable test functions `g` on `E` have
small modulus. The function `f` is arbitrary: it need not have one-sided limits.

* `TauCeti.cadlagModulus_le_of_comp`: a criterion for an arbitrary family of test functions,
  with values in arbitrary spaces.
* `IsCompact.exists_finset_cadlagModulus_lt`: if `K` is compact and `H` is a set of real functions
  that approximates every bounded continuous function uniformly on compact sets, then for each
  `ε > 0` there are finitely many `h ∈ H` such that `w'(f, δ, T) < ε` as soon as
  `w'(h ∘ f, δ', T') < 1` for these `h`, where `T > 0`, `2 δ < δ'` and `T + δ' ≤ T'`.

It is not enough that the test functions separate the points of `K`. The function
`f = (1_{[1, ∞)}, 1_{[1 + h, ∞)})` with values in `ℝ × ℝ` makes two jumps within time `h`, but each
of its coordinates makes only one. What is needed is that, for each `x ∈ K`, a single test function
tells `x` apart from all the points of `K` that are far from `x`: if `f t = x`, then `f` stays close
to `x` on a long interval around `t`, because the composition with this test function does.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, proof of Theorem 9.1, p. 142, for the use of test functions that approximate truncated
  distances to the points of a finite net.
-/

public section

open Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {E : Type*} [PseudoEMetricSpace E] {K : Set E} {δ δ' T T' : ℝ≥0}

/-- **Test functions bound the càdlàg modulus.** Let `f` be a function with values in `K` before
`T'`. Suppose that for each `x ∈ K` a single `g i` has the property that every `y ∈ K` with `g i y`
within `b` of `g i x` is within `c` of `x`. If `w'(g i ∘ f, δ', T') < b` for every `i`, then
`w'(f, δ, T) ≤ 4 c` whenever `T > 0`, `2 δ < δ'` and `T + δ' ≤ T'`. The family of the `g i` may be
infinite, and neither the `g i` nor `f` need have any continuity property. -/
theorem cadlagModulus_le_of_comp {f : ℝ≥0 → E} {ι : Type*} {F : ι → Type*}
    [∀ i, PseudoEMetricSpace (F i)] {g : ∀ i, E → F i} {b c : ℝ≥0∞} (hT : 0 < T)
    (hδ : 2 * δ < δ') (hT' : T + δ' ≤ T') (hK : ∀ t < T', f t ∈ K)
    (hg : ∀ x ∈ K, ∃ i, ∀ y ∈ K, edist (g i y) (g i x) < b → edist y x ≤ c)
    (hmod : ∀ i, cadlagModulus (g i ∘ f) δ' T' < b) : cadlagModulus f δ T ≤ 4 * c := by
  -- Every `t < T` lies in an interval longer than `δ'`, before `T'`, with values close to `f t`.
  have key : ∀ t < T, ∃ u v, u + δ' < v ∧ t ∈ Ico u v ∧ ediam (f '' Ico u v) ≤ 2 * c := by
    intro t ht
    have htT' : t < T' := ht.trans_le (le_self_add.trans hT')
    obtain ⟨i, hi⟩ := hg (f t) (hK t htT')
    obtain ⟨u, v, huv, htuv, h⟩ := exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt (hmod i) htT'
    have hclose {s : ℝ≥0} (hs : s ∈ Ico u (min v T')) : edist (f s) (f t) ≤ c :=
      hi _ (hK s (hs.2.trans_le (min_le_right _ _))) (h s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    refine ⟨u, min v T', lt_min huv (by linarith [htuv.1]), ⟨htuv.1, lt_min htuv.2 htT'⟩,
      ediam_image_le_iff.2 fun s hs r hr ↦ ?_⟩
    rw [two_mul]
    exact (edist_triangle_right _ _ (f t)).trans (add_le_add (hclose hs) (hclose hr))
  refine (cadlagModulus_le_of_forall_exists_ediam_image_Ico_le hT hδ key).trans_eq ?_
  ring

/-- **Finitely many test functions bound the càdlàg modulus on a compact set.** Let `K` be compact
and let `H` be a set of real functions that approximates every bounded continuous function uniformly
on compact sets. For every `ε > 0` there is a finite subset `F` of `H` such that any function `f`
with values in `K` before `T'` satisfies `w'(f, δ, T) < ε` as soon as `w'(h ∘ f, δ', T') < 1` for
every `h ∈ F`, where `T > 0`, `2 δ < δ'` and `T + δ' ≤ T'`. The set `F` does not depend on `f`, on
`δ` and `δ'`, nor on `T` and `T'`. -/
theorem _root_.IsCompact.exists_finset_cadlagModulus_lt (hK : IsCompact K) {H : Set (E → ℝ)}
    (hH : ∀ f : E →ᵇ ℝ, ⇑f ∈ closureOnCompacts H) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Finset (E → ℝ), ↑F ⊆ H ∧ ∀ (f : ℝ≥0 → E) (δ δ' T T' : ℝ≥0), 0 < T → 2 * δ < δ' →
      T + δ' ≤ T' → (∀ t < T', f t ∈ K) → (∀ h ∈ F, cadlagModulus (h ∘ f) δ' T' < 1) →
      cadlagModulus f δ T < ε := by
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨F, hFH, hF⟩ := hK.exists_finset_forall_dist_lt_imp_mem hH
    (edist_mem_uniformity (ENNReal.div_pos hr.ne' (ENNReal.ofNat_ne_top (n := 4))))
  refine ⟨F, hFH, fun f δ δ' T T' hT hδ hT' hfK hmod ↦ ?_⟩
  refine (cadlagModulus_le_of_comp (g := fun h : F ↦ (h : E → ℝ)) (b := 1) hT hδ hT' hfK
    (fun x hx ↦ ?_) fun h ↦ hmod h h.property).trans_lt (ENNReal.mul_div_le.trans_lt hrε)
  obtain ⟨h, hhF, hh⟩ := hF x hx
  exact ⟨⟨h, hhF⟩, fun y hy hyx ↦ (hh y hy (by simpa [edist_dist] using hyx)).le⟩

end TauCeti
