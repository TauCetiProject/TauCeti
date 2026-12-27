/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.InductiveDimension.Classes
public import TauCeti.Geometry.Manifold.FiberProduct.Iterated.Basic

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Sets.Closeds
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Analysis.Convex.ApproximateExtension
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.Separation.ZeroDimensional

/-!
# Continuous cochains on the Čech nerve of a map of compact spaces

For a map `p : T → S` of topological spaces, the continuous maps on the iterated fibre products
`T ×_S ⋯ ×_S T` with values in a topological abelian group `E` form the Čech complex
`C(T, E) → C(T ×_S T, E) → C(T ×_S T ×_S T, E) → ⋯`, whose differential is
`TauCeti.IteratedFiberProduct.coboundary`.

Let `T` and `S` be compact Hausdorff spaces and let `E` be a real Banach space. Then this complex is
exact in positive degrees, with an almost optimal bound: every cocycle `f` is the coboundary of a
cochain of norm at most `(1 + ε) * ‖f‖`, for every `ε > 0`
(`TauCeti.IteratedFiberProduct.exists_coboundary_eq_norm_le`). Continuous maps on `S` pull back to
cocycles in degree `0` (`TauCeti.IteratedFiberProduct.coboundary_comp_baseProj`), and if `p` is
surjective, every cocycle in degree `0` arises in this way, with the same norm
(`TauCeti.IteratedFiberProduct.exists_comp_baseProj_eq`).

Over the fibre through a point `t`, inserting `t` as a new coordinate is a contracting homotopy
(`TauCeti.IteratedFiberProduct.sum_apply_cons_face_of_coboundary_eq_zero`). Extending the resulting
primitive from the fibre to all of `T ×_S ⋯ ×_S T`, and gluing over `S` by a partition of unity,
gives primitives up to an arbitrarily small error. Completeness of `E` removes the error.

When `S` is zero-dimensional and `E` is discrete, the Čech complex is likewise exact in positive
degrees (`TauCeti.IteratedFiberProduct.exists_coboundary_eq_of_discrete`): the contracting homotopy
on each fibre extends to a locally constant cochain on a clopen neighbourhood of the base point, and
finitely many pairwise disjoint clopen neighbourhoods cover the image of `p`.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture III, proof of Theorem 3.2
  (integer-valued functions, hypercovers of a profinite set by profinite sets) and Theorem 3.3
  (real-valued functions, hypercovers of a compact Hausdorff space by profinite sets).
-/

public section

open Function Set Topology

namespace TauCeti.IteratedFiberProduct

variable {T S : Type*} [TopologicalSpace T] {p : T → S}

section Coboundary

variable (p) (E : Type*) [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- The Čech differential on continuous cochains with values in `E`: the alternating sum of the
restrictions along the face maps of the iterated fibre products of `p`. -/
def coboundary (m : ℕ) :
    C(IteratedFiberProduct p (m + 1), E) →L[ℤ] C(IteratedFiberProduct p (m + 2), E) where
  toFun f := ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • f.comp ⟨face i, continuous_face i⟩
  map_add' f g := by
    simp only [ContinuousMap.add_comp, smul_add, Finset.sum_add_distrib]
  map_smul' n f := by
    simp only [ContinuousMap.smul_comp, Finset.smul_sum, smul_comm n, RingHom.id_apply]
  cont := continuous_finsetSum _ fun i _ ↦
    (ContinuousMap.continuous_precomp ⟨face i, continuous_face i⟩).const_smul ((-1 : ℤ) ^ (i : ℕ))

variable {p E}

/-- The value of a coboundary is the alternating sum of the values at the faces. -/
@[simp]
theorem coboundary_apply {m : ℕ} (f : C(IteratedFiberProduct p (m + 1), E))
    (y : IteratedFiberProduct p (m + 2)) :
    coboundary p E m f y = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • f (face i y) := by
  simp [coboundary]

/-- The Čech differential squares to zero. -/
@[simp]
theorem coboundary_coboundary {m : ℕ} (f : C(IteratedFiberProduct p (m + 1), E)) :
    coboundary p E (m + 1) (coboundary p E m f) = 0 := by
  ext y
  simp only [coboundary_apply, zero_apply]
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ f (face j (face i y))) fun i j hij ↦ by rw [face_face_succ hij]

/-- A continuous map pulled back from the base is a cocycle in degree zero. -/
@[simp]
theorem coboundary_comp_baseProj [TopologicalSpace S] (p : C(T, S)) (g : C(S, E)) :
    coboundary p E 0 (g.comp ⟨baseProj, continuous_baseProj p.continuous 0⟩) = 0 := by
  ext y
  simp [Fin.sum_univ_two]

/-- **The contracting homotopy on a fibre.** If `f` is a cocycle and `t` lies over the base point
of `y`, then `f y` is the value at `y` of the coboundary of `z ↦ f (t, z)`, a function which is
defined on the fibre of `t` only. -/
theorem sum_apply_cons_face_of_coboundary_eq_zero {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0)
    (t : T) (y : IteratedFiberProduct p (m + 2)) (h : p t = baseProj y) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
      f (cons t (face i y) (h.trans (baseProj_face i y).symm)) = f y := by
  have := congr($hf (cons t y h))
  rw [coboundary_apply, Fin.sum_univ_succ] at this
  refine (sub_eq_zero.1 ?_).symm
  simpa [pow_succ, ← sub_eq_add_neg] using this

end Coboundary

section Norm

variable [CompactSpace T] [T2Space T] [TopologicalSpace S] [T2Space S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over a single fibre, a cocycle is approximated by the coboundaries of cochains of no larger
norm. -/
private theorem exists_norm_coboundary_apply_sub_lt (p : C(T, S)) {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0)
    {δ : ℝ} (hδ : 0 < δ) (s : S) :
    ∃ g : C(IteratedFiberProduct p (m + 1), E), ‖g‖ ≤ ‖f‖ ∧
      ∀ y, baseProj y = s → ‖coboundary p E m g y - f y‖ < δ := by
  by_cases hs : ∃ t, p t = s
  swap
  · exact ⟨0, by simp, fun y hy ↦ (hs ⟨eval 0 y, (map_eval_eq_baseProj y 0).trans hy⟩).elim⟩
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨F, hF, hFf⟩ := f.exists_norm_sub_lt_of_isClosedEmbedding
    (isClosedEmbedding_coe_iteratedFiberProduct p.continuous (m + 2)) (δ := δ / (m + 2))
    (by positivity)
  refine ⟨⟨fun y ↦ F (Fin.cons t y.val), by fun_prop⟩,
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y ↦ hF _, fun y hy ↦ ?_⟩
  rw [coboundary_apply, ← sum_apply_cons_face_of_coboundary_eq_zero hf t y hy.symm,
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin (m + 2), ‖_‖ := norm_sum_le _ _
    _ < ∑ i : Fin (m + 2), δ / (m + 2) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun i _ ↦ by
          rw [← smul_sub, ← Int.cast_smul_eq_zsmul ℝ, norm_smul]
          simpa using hFf (cons t (face i y) (hy.symm.trans (baseProj_face i y).symm))
    _ = δ := by
      simp
      field_simp

/-- A cocycle is approximated uniformly by the coboundaries of cochains of no larger norm. -/
private theorem exists_norm_coboundary_sub_le [CompactSpace S] (p : C(T, S)) {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(IteratedFiberProduct p (m + 1), E), ‖g‖ ≤ ‖f‖ ∧ ‖coboundary p E m g - f‖ ≤ δ := by
  let t (s : S) : Set C(IteratedFiberProduct p (m + 1), E) := Metric.closedBall 0 ‖f‖ ∩
    ⋂ (y) (_ : baseProj y = s), {g | coboundary p E m g y ∈ Metric.ball (f y) δ}
  have ht (s) : Convex ℝ (t s) := by
    refine (convex_closedBall _ _).inter <| convex_iInter₂ fun y _ ↦
      (convex_ball (f y) δ).is_linear_preimage ⟨fun g h ↦ ?_, fun c g ↦ ?_⟩
    · simp only [map_add, add_apply]
    · simp [Finset.smul_sum, smul_comm c]
  have hloc (s) : ∃ g, ∀ᶠ s' in 𝓝 s, g ∈ t s' := by
    obtain ⟨g, hgf, hg⟩ := exists_norm_coboundary_apply_sub_lt p hf hδ s
    have := (continuous_baseProj p.continuous (m + 1)).isClosedMap.eventually_nhds_fiber
      (p := fun y ↦ ‖coboundary p E m g y - f y‖ < δ) s fun y hy ↦
        ((map_continuous _).sub f.continuous).norm.continuousAt.eventually_lt_const (hg y hy)
    exact ⟨g, this.mono fun s' hs' ↦
      ⟨by simpa using hgf, mem_iInter₂.2 fun y hy ↦ mem_ball_iff_norm.2 (hs' y hy)⟩⟩
  obtain ⟨G, hG⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  have hcont := continuous_baseProj p.continuous m
  refine ⟨⟨fun y ↦ G (baseProj y) y, by fun_prop⟩,
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y ↦ ?_,
    (ContinuousMap.norm_le _ hδ.le).2 fun y ↦ ?_⟩
  · exact ((G (baseProj y)).norm_coe_le_norm y).trans (by simpa using (hG (baseProj y)).1)
  · have : ‖coboundary p E m (G (baseProj y)) y - f y‖ < δ :=
      mem_ball_iff_norm.1 (mem_iInter₂.1 (hG (baseProj y)).2 y rfl)
    simpa using this.le

/-- **The Čech complex of continuous functions with values in a Banach space is exact in positive
degrees**: for a map of compact Hausdorff spaces, every cocycle `f` is the coboundary of a cochain
of norm at most `(1 + ε) * ‖f‖`. -/
theorem exists_coboundary_eq_norm_le [CompactSpace S] [CompleteSpace E] (p : C(T, S)) {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(IteratedFiberProduct p (m + 1), E),
      coboundary p E m g = f ∧ ‖g‖ ≤ (1 + ε) * ‖f‖ := by
  let d := (coboundary p E m).codRestrict (coboundary p E (m + 1)).ker coboundary_coboundary
  have happrox (f' : (coboundary p E (m + 1)).ker) :
      ∃ g, dist (d g) f' ≤ ε / (1 + ε) * ‖f'‖ ∧ ‖g‖ ≤ 1 * ‖f'‖ := by
    rcases eq_or_ne f' 0 with rfl | hf0
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨g, hgf, hg⟩ := exists_norm_coboundary_sub_le p f'.property (δ := ε / (1 + ε) * ‖f'‖)
      (by have := norm_pos_iff.2 hf0; positivity)
    exact ⟨g, by rw [dist_eq_norm]; exact hg, by simpa using hgf⟩
  obtain ⟨g, hg, hgf⟩ := d.exists_preimage_norm_le_of_approx
    ((div_lt_one (by positivity)).2 (by linarith)) happrox ⟨f, hf⟩
  refine ⟨g, congrArg Subtype.val hg, hgf.trans_eq ?_⟩
  rw [one_sub_div (by positivity)]
  simp

omit [NormedSpace ℝ E] [T2Space T] in
/-- **The Čech complex of continuous functions in degree zero**: for a surjection of compact
Hausdorff spaces, every cocycle `f` in degree zero comes from a continuous map on the base with the
same norm. -/
theorem exists_comp_baseProj_eq [CompactSpace S] {p : C(T, S)} (hp : Surjective p)
    {f : C(IteratedFiberProduct p 1, E)} (hf : coboundary p E 0 f = 0) :
    ∃ g : C(S, E), g.comp ⟨baseProj, continuous_baseProj p.continuous 0⟩ = f ∧ ‖g‖ = ‖f‖ := by
  let b : C(IteratedFiberProduct p 1, S) := ⟨baseProj, continuous_baseProj p.continuous 0⟩
  have hb : Surjective b := surjective_baseProj_iff.2 hp
  have hfb : FactorsThrough f b := fun y z hyz ↦ by
    have hy : const 1 (y.val 0) = y := ext (Fin.forall_fin_one.2 (by simp))
    have := congr($hf (cons (y.val 0) z ((baseProj_eq_apply y 0).symm.trans hyz)))
    rw [coboundary_apply, Fin.sum_univ_two, face_zero_cons, face_one_cons, hy] at this
    exact (sub_eq_zero.1 (by simpa [← sub_eq_add_neg] using this)).symm
  have hq : IsQuotientMap b := .of_surjective_continuous hb b.continuous
  have hg : (hq.lift f hfb).comp b = f := hq.lift_comp f hfb
  refine ⟨hq.lift f hfb, hg, ?_⟩
  have h : (BoundedContinuousFunction.mkOfCompact (hq.lift f hfb)).compContinuous b =
      .mkOfCompact f := BoundedContinuousFunction.ext fun y ↦ congr($hg y)
  rw [← BoundedContinuousFunction.norm_mkOfCompact,
    ← BoundedContinuousFunction.norm_compContinuous_eq_of_surjective _ b hb, h,
    BoundedContinuousFunction.norm_mkOfCompact]

end Norm

section Discrete

variable [CompactSpace T] [T2Space T] [TopologicalSpace S] [T2Space S] [ZeroDimensionalSpace S]
  {E : Type*} [TopologicalSpace E] [AddCommGroup E] [DiscreteTopology E]

/-- Over a single fibre of a map to a zero-dimensional Hausdorff space, a discrete-valued cocycle
is the coboundary of a globally continuous cochain. -/
private theorem exists_coboundary_eq_on_fiber_of_discrete (p : C(T, S)) {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0) (s : S) :
    ∃ g : C(IteratedFiberProduct p (m + 1), E),
      ∀ y, baseProj y = s → coboundary p E m g y = f y := by
  by_cases hs : ∃ t, p t = s
  swap
  · exact ⟨0, fun y hy ↦ (hs ⟨eval 0 y, (map_eval_eq_baseProj y 0).trans hy⟩).elim⟩
  obtain ⟨t, rfl⟩ := hs
  let fib : Set (IteratedFiberProduct p (m + 1)) := {z | baseProj z = p t}
  have hfib : IsCompact fib :=
    (isClosed_eq (continuous_baseProj p.continuous m) _root_.continuous_const).isCompact
  have hconn : ∀ z ∈ fib, connectedComponent z ⊆ fib := fun z hz w hw ↦ by
    have hpre : IsPreconnected (baseProj '' connectedComponent z) :=
      isPreconnected_connectedComponent.image baseProj
        (continuous_baseProj p.continuous m).continuousOn
    exact (hpre.subsingleton ⟨w, hw, rfl⟩ ⟨z, mem_connectedComponent, rfl⟩).trans hz
  have hcons : Continuous fun z : fib ↦ cons t z.val z.property.symm :=
    Continuous.subtype_mk (by
      simp_rw [coe_cons]
      exact continuous_pi fun i ↦ Fin.cases _root_.continuous_const
        (fun j ↦ (continuous_apply j).comp (continuous_subtypeVal.comp continuous_subtypeVal)) i) _
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq_of_discrete_of_connectedComponent_subset
    hfib hconn ⟨fun z ↦ f (cons t z.val z.property.symm), f.continuous.comp hcons⟩
  refine ⟨g, fun y hy ↦ ?_⟩
  rw [coboundary_apply, ← sum_apply_cons_face_of_coboundary_eq_zero hf t y hy.symm]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (DFunLike.congr_fun hg ⟨face i y, (baseProj_face i y).trans hy⟩)

/-- **The Čech complex of continuous functions with values in a discrete abelian group is exact in
positive degrees** for a map from a compact Hausdorff space to a zero-dimensional Hausdorff
space. -/
theorem exists_coboundary_eq_of_discrete (p : C(T, S)) {m : ℕ}
    {f : C(IteratedFiberProduct p (m + 2), E)} (hf : coboundary p E (m + 1) f = 0) :
    ∃ g : C(IteratedFiberProduct p (m + 1), E), coboundary p E m g = f := by
  classical
  choose G hG using exists_coboundary_eq_on_fiber_of_discrete p hf
  -- Each fibre primitive remains valid over a clopen neighbourhood of its base point.
  have hloc (s : S) : ∃ C : TopologicalSpace.Clopens S,
      s ∈ C ∧ ∀ y, baseProj y ∈ C → coboundary p E m (G s) y = f y := by
    have hev := (continuous_baseProj p.continuous (m + 1)).isClosedMap.eventually_nhds_fiber
      (p := fun y ↦ coboundary p E m (G s) y = f y) s fun y hy ↦
        Filter.mem_of_superset
          (((isOpen_discrete {0}).preimage
            ((coboundary p E m (G s)).continuous.sub f.continuous)).mem_nhds
            (by simpa [sub_eq_zero] using hG s y hy))
          fun _ h ↦ sub_eq_zero.1 h
    obtain ⟨C, ⟨hCc, hsC⟩, hCf⟩ := (nhds_basis_isClopen s).mem_iff.1 hev
    exact ⟨⟨C, hCc⟩, hsC, fun y hy ↦ hCf hy y rfl⟩
  choose C hsC hCG using hloc
  obtain ⟨t, ht⟩ := (isCompact_range p.continuous).elim_finite_subcover (fun s ↦ (C s : Set S))
    (fun s ↦ (C s).isClopen.isOpen) fun s _ ↦ mem_iUnion.2 ⟨s, hsC s⟩
  -- Refine the finite clopen cover of `range p` to pairwise disjoint clopens.
  obtain ⟨W, hWle, hWsup, hWd⟩ := Fintype.exists_disjointed_le (fun s : t ↦ C s.val)
  have hWcov : range p ⊆ ⋃ s : t, (W s : Set S) := by
    have : (⋃ s : t, (W s : Set S)) = ⋃ s : t, (C s.val : Set S) := by
      simpa only [← SetLike.coe_set_eq, TopologicalSpace.Clopens.coe_finset_sup, Finset.mem_univ,
        iUnion_true] using congrArg (SetLike.coe : TopologicalSpace.Clopens S → Set S) hWsup
    rw [this]
    exact ht.trans (iUnion₂_subset fun s hs ↦ subset_iUnion_of_subset ⟨s, hs⟩ Subset.rfl)
  let gFun (z : IteratedFiberProduct p (m + 1)) : E :=
    ∑ s : t, (baseProj (π := p) (m := m) ⁻¹' (W s : Set S)).indicator (G s.val) z
  have hgCont : Continuous gFun := continuous_finsetSum _ fun s _ ↦
    ((W s).isClopen.preimage (continuous_baseProj p.continuous m)).continuous_indicator
      (G s.val).continuous
  refine ⟨⟨gFun, hgCont⟩, ContinuousMap.ext fun y ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := mem_iUnion.1 (hWcov ⟨eval 0 y, map_eval_eq_baseProj y 0⟩)
  have hEq : coboundary p E m ⟨gFun, hgCont⟩ y = coboundary p E m (G s₀.val) y := by
    simp only [coboundary_apply, ContinuousMap.coe_mk, gFun]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    have hi : face i y ∈ baseProj (π := p) (m := m) ⁻¹' (W s₀ : Set S) := by
      simpa only [mem_preimage, baseProj_face] using hs₀
    exact (Finset.sum_eq_single s₀
      (fun s _ hne ↦ Set.indicator_of_notMem (fun hs ↦
        Set.disjoint_left.1 (TopologicalSpace.Clopens.coe_disjoint.2 (hWd hne))
          (by simpa only [mem_preimage, baseProj_face] using hs)
          (by simpa only [mem_preimage, baseProj_face] using hi)) _)
      fun h ↦ (h (Finset.mem_univ s₀)).elim).trans (Set.indicator_of_mem hi _)
  exact hEq.trans (hCG s₀.val y (hWle s₀ hs₀))

end Discrete

end TauCeti.IteratedFiberProduct
