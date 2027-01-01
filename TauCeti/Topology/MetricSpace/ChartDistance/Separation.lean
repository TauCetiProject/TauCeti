/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-! # Collision separation for a finite retained region

On separated compact pieces a positive distance gap in the limit prevents new
identifications in the approximating source spaces.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology
open scoped NNReal

namespace TauCeti

variable {ι Q Y : Type*} [MetricSpace Q] [MetricSpace Y]
  {X : ι → Type*} {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
  {q : Y → Q} {qOld : ∀ i, X i → Q} {F : ∀ k, Q → M k}
  {e : ∀ k, Y → M k} {eOld : ∀ k i, X i → M k} {b : ℕ → Y → Y}
  {s : Finset ι} {K : ∀ i, Set (X i)} {A : Set Q} {C : Set Y}

private theorem corrected_distance_of_finite_cover
    (hcover : A ⊆ ⋃ i ∈ s, qOld i '' K i)
    (happrox : ∀ i ∈ s, TendstoUniformlyOn
      (fun k x ↦ dist (F k (qOld i x)) (eOld k i x)) (fun _ ↦ 0) atTop (K i))
    (hpair : ∀ i ∈ s, TendstoUniformlyOn
      (fun k (p : X i × Y) ↦ dist (eOld k i p.1) (e k p.2))
      (fun p ↦ dist (qOld i p.1) (q p.2)) atTop (K i ×ˢ C))
    {L : ℝ≥0} (hL : ∀ᶠ k in atTop, LipschitzWith L (e k))
    (hb : TendstoUniformlyOn b id atTop C) :
    TendstoUniformlyOn (fun k (p : Q × Y) ↦ dist (F k p.1) (e k (b k p.2)))
      (fun p ↦ dist p.1 (q p.2)) atTop (A ×ˢ C) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let D : ℝ := (L : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hε' : 0 < ε / 3 := by positivity
  have ha := s.eventually_all.mpr fun i hi ↦
    Metric.tendstoUniformlyOn_iff.mp (happrox i hi) _ hε'
  have hp := s.eventually_all.mpr fun i hi ↦
    Metric.tendstoUniformlyOn_iff.mp (hpair i hi) _ hε'
  filter_upwards [ha, hp, hL, Metric.tendstoUniformlyOn_iff.mp hb _ (div_pos hε' hD)]
    with k hka hkp hkL hkb p hp
  obtain ⟨i, hi, x, hx, hqx⟩ : ∃ i ∈ s, ∃ x ∈ K i, qOld i x = p.1 := by
    simpa only [mem_iUnion, exists_prop, mem_image] using hcover hp.1
  have ho : dist (eOld k i x) (F k (qOld i x)) < ε / 3 := by
    rw [dist_comm]
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using hka i hi x hx
  have hn : dist (e k p.2) (e k (b k p.2)) < ε / 3 := calc
    _ ≤ (L : ℝ) * dist p.2 (b k p.2) := hkL.dist_le_mul _ _
    _ ≤ D * dist p.2 (b k p.2) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε / 3 := by
      simpa only [id_eq, mul_comm D] using (lt_div_iff₀ hD).mp (hkb p.2 hp.2)
  have hpair' := hkp i hi (x, p.2) ⟨hx, hp.2⟩
  have hmove := dist_dist_dist_le (eOld k i x) (e k p.2) (F k (qOld i x)) (e k (b k p.2))
  rw [← hqx]
  exact (dist_triangle _ (dist (eOld k i x) (e k p.2)) _).trans_lt (by
    linarith only [hpair', hmove, ho, hn])

/-- Maps eventually injective on the retained open region and a corrected new chart identify exactly
the common limit points on the inner compact core. Finite retained chart representatives
supply the distance estimate; the old embedding need not be given by a single chart. -/
public theorem eventually_eq_iff_of_tendstoUniformlyOn_dist
    {A' V : Set Q} (hq : Continuous q) (hA : IsCompact A) (hC : IsCompact C)
    (hAA' : A ⊆ interior A') (hA'V : A' ⊆ V)
    (hF : ∀ᶠ k in atTop, InjOn (F k) V)
    (hcover : A ⊆ ⋃ i ∈ s, qOld i '' K i)
    (happrox : ∀ i ∈ s, TendstoUniformlyOn
      (fun k x ↦ dist (F k (qOld i x)) (eOld k i x)) (fun _ ↦ 0) atTop (K i))
    (hpair : ∀ i ∈ s, TendstoUniformlyOn
      (fun k (p : X i × Y) ↦ dist (eOld k i p.1) (e k p.2))
      (fun p ↦ dist (qOld i p.1) (q p.2)) atTop (K i ×ˢ C))
    {L : ℝ≥0} (hL : ∀ᶠ k in atTop, LipschitzWith L (e k))
    (hb : TendstoUniformlyOn b id atTop C)
    (hagree : ∀ᶠ k in atTop, ∀ y ∈ C, q y ∈ A' → e k (b k y) = F k (q y)) :
    ∀ᶠ k in atTop, ∀ p ∈ A, ∀ y ∈ C, F k p = e k (b k y) ↔ p = q y := by
  have hd := corrected_distance_of_finite_cover hcover happrox hpair hL hb
  let W := q ⁻¹' interior A'
  let S := A ×ˢ C \ (univ : Set Q) ×ˢ W
  have hS : IsCompact S := (hA.prod hC).diff (isOpen_univ.prod (isOpen_interior.preimage hq))
  have hnear : ∀ᶠ k in atTop, ∀ p ∈ A, ∀ y ∈ C, F k p = e k (b k y) → q y ∈ interior A' := by
    have hpos := (hd.mono (show S ⊆ A ×ˢ C from sdiff_subset)).eventually_mapsTo_of_isOpen
      (W := Ioi 0) hS (continuous_fst.dist (hq.comp continuous_snd)).continuousOn isOpen_Ioi
      fun z hz ↦ dist_pos.mpr fun he ↦
        hz.2 ⟨mem_univ _, show q z.2 ∈ interior A' from he ▸ hAA' hz.1.1⟩
    filter_upwards [hpos] with k hk p hp y hy heq
    by_contra hy'
    have hsmall : 0 < dist (F k p) (e k (b k y)) :=
      hk (show (p, y) ∈ S from ⟨⟨hp, hy⟩, fun h ↦ hy' h.2⟩)
    simp only [heq, dist_self, lt_self_iff_false] at hsmall
  filter_upwards [hnear, hF, hagree] with k hk hFk ha p hp y hy
  constructor
  · intro he
    have hpV := hA'V (interior_subset (hAA' hp))
    have hyA' := interior_subset (hk p hp y hy he)
    exact hFk hpV (hA'V hyA') (he.trans (ha y hy hyA'))
  · intro he
    subst p
    exact (ha y hy (interior_subset (hAA' hp))).symm

end TauCeti
