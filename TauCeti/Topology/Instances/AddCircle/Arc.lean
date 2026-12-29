/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.Algebra.AddCircle

/-!
# Arcs of an additive circle

An interval `[a, b]` of `ℝ` shorter than the period `p` maps injectively to `AddCircle p`, since
the quotient map is injective on `[a, a + p)`. A continuous injection of a compact space into a
Hausdorff space is a closed embedding, so the image of `[a, b]` is a closed arc homeomorphic to
`[a, b]`. It is always compact, and contractible when `a ≤ b`, the interval being convex.

For a closed set missing the class of `a`, the complement of its preimage is a neighborhood
of both `a` and `a + p`. Shortening the period at both ends gives an interval whose projected
interior contains the closed set. For a closed map from an additive circle, apply this to the
closure of the preimage of a target set. The kernel image of the projected interior is an open
neighborhood of the target set.

Two closed arcs with the same ends can meet only there: for `0 ≤ p` in a linearly ordered field, the
two half-circles from `0` to its antipode `p / 2`, the images of `[0, p / 2]` under `s ↦ s` and
`s ↦ -s`, meet only at `0` and `p / 2`.

## Main results

* `TauCeti.AddCircle.isClosedEmbedding_coe_comp_subtypeVal_Icc`: for `b < a + p`, the map
  `[a, b] → ℝ / pℤ` is a closed embedding.
* `TauCeti.AddCircle.contractibleSpace_range_coe_Icc`: for `a ≤ b < a + p`, the image of `[a, b]`
  in `ℝ / pℤ` is contractible.
* `IsClosed.exists_Icc_inside_period_and_subset_image_Ioo` covers a closed set missing a
  circle point by the projection of the interior of a shorter period interval.
* `TauCeti.AddCircle.exists_isOpen_superset_and_range_inter_subset_image_Icc` gives an open
  neighborhood where an injectively projected interval retains the trace of a closed map.
* `AddCircle.image_Icc_inter_image_neg_Icc`: the two half-circles from `0` to its antipode meet
  only at their ends.
-/

public section

open Set Topology

namespace TauCeti.AddCircle

variable {p a b : ℝ}

/-- **An interval shorter than the period embeds in the circle**: for `b < a + p`, the map
`[a, b] → ℝ / pℤ` is a closed embedding. -/
theorem isClosedEmbedding_coe_comp_subtypeVal_Icc (hbp : b < a + p) :
    IsClosedEmbedding fun x : Icc a b ↦ ((x : ℝ) : AddCircle p) :=
  ((AddCircle.continuous_mk' p).comp continuous_subtypeVal).isClosedEmbedding fun x y hxy ↦
    Subtype.ext <| AddCircle.injOn_coe_Ico p a ⟨x.property.1, x.property.2.trans_lt hbp⟩
      ⟨y.property.1, y.property.2.trans_lt hbp⟩ hxy

/-- **A closed arc of the circle is contractible**: for `a ≤ b < a + p`, the image of `[a, b]` in
`ℝ / pℤ` is homeomorphic to `[a, b]`, hence contractible. -/
theorem contractibleSpace_range_coe_Icc (hab : a ≤ b) (hbp : b < a + p) :
    ContractibleSpace (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) :=
  have := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  (isClosedEmbedding_coe_comp_subtypeVal_Icc hbp).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- If a closed subset `C` of the additive circle avoids the class of `a`, there is a
nondegenerate closed interval inside `(a, a + p)` whose projected interior contains `C`. -/
theorem _root_.IsClosed.exists_Icc_inside_period_and_subset_image_Ioo {𝕜 : Type*}
    [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜] [DenselyOrdered 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p : 𝕜} [Fact (0 < p)]
    {C : Set (AddCircle p)} (hC : IsClosed C) {a : 𝕜} (ha : (a : AddCircle p) ∉ C) :
    ∃ u v : 𝕜, a < u ∧ u < v ∧ v < a + p ∧ C ⊆ ((↑) : 𝕜 → AddCircle p) '' Ioo u v := by
  let S := (((↑) : 𝕜 → AddCircle p) ⁻¹' C)ᶜ
  have hS : IsOpen S := (hC.preimage (AddCircle.continuous_mk' p)).isOpen_compl
  have haS : a ∈ S := ha
  have hpS : a + p ∈ S := by
    simpa only [S, mem_compl_iff, mem_preimage, AddCircle.coe_add_period] using ha
  obtain ⟨x, hax, hxp⟩ := exists_between (lt_add_of_pos_right a (Fact.out : 0 < p))
  obtain ⟨l, hl, hlS⟩ := exists_Ico_subset_of_mem_nhds' (hS.mem_nhds haS) hax
  obtain ⟨r, hr, hrS⟩ := exists_Ioc_subset_of_mem_nhds' (hS.mem_nhds hpS) hxp
  obtain ⟨u, hau, hul⟩ := exists_between hl.1
  obtain ⟨v, hrv, hvp⟩ := exists_between hr.2
  have hu : Icc a u ⊆ S := (Icc_subset_Ico_right hul).trans hlS
  have hv : Icc v (a + p) ⊆ S := (Icc_subset_Ioc_left hrv).trans hrS
  have hCperiod : C ⊆ ((↑) : 𝕜 → AddCircle p) '' Ioo a (a + p) := by
    have hcoe : ⇑(AddCircle.openPartialHomeomorphCoe p a) = ((↑) : 𝕜 → AddCircle p) :=
      funext (AddCircle.openPartialHomeomorphCoe_apply p a)
    have h := (AddCircle.openPartialHomeomorphCoe p a).image_source_eq_target
    rw [OpenPartialHomeomorph.coe_toPartialEquiv, hcoe, AddCircle.openPartialHomeomorphCoe_source,
      AddCircle.openPartialHomeomorphCoe_target] at h
    rwa [h, subset_compl_singleton_iff]
  have huv : u < v := (hul.trans_le (hl.2.trans hr.1)).trans hrv
  refine ⟨u, v, hau, huv, hvp, ?_⟩
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hCperiod hz
  exact ⟨t, ⟨lt_of_not_ge fun h ↦ hu ⟨ht.1.le, h⟩ hz,
    lt_of_not_ge fun h ↦ hv ⟨h, ht.2.le⟩ hz⟩, rfl⟩

/-- Let `f` be a closed map from the additive circle of a densely ordered Archimedean additive
group. If the closure of the preimage of `K` misses a circle parameter, there is an open
neighborhood `U` of `K` and an interval `[u, v]` that projects injectively to the circle. Both
endpoints map outside `U`, and the image of `[u, v]` under the periodic parametrization contains
the whole trace of `f` in `U`. -/
theorem exists_isOpen_superset_and_range_inter_subset_image_Icc {𝕜 : Type*}
    [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜] [DenselyOrdered 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p : 𝕜} [Fact (0 < p)]
    {M : Type*} [TopologicalSpace M] (f : AddCircle p → M) (hf : IsClosedMap f)
    {K : Set M} (hmiss : ∃ z, z ∉ closure (f ⁻¹' K)) :
    ∃ u v : 𝕜, u < v ∧ InjOn ((↑) : 𝕜 → AddCircle p) (Icc u v) ∧
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ f (u : AddCircle p) ∉ U ∧
        f (v : AddCircle p) ∉ U ∧
        range f ∩ U ⊆ (f ∘ ((↑) : 𝕜 → AddCircle p)) '' Icc u v := by
  obtain ⟨z, hz⟩ := hmiss
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨u, v, hau, huv, hva, hinside⟩ :=
    isClosed_closure.exists_Icc_inside_period_and_subset_image_Ioo hz
  have hi : InjOn ((↑) : 𝕜 → AddCircle p) (Icc u v) :=
    (AddCircle.injOn_coe_Ico p a).mono ((Icc_subset_Ico_iff huv.le).mpr ⟨hau.le, hva⟩)
  let A := ((↑) : 𝕜 → AddCircle p) '' Ioo u v
  have hAo : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let U := Set.kernImage f A
  have hUo : IsOpen U := isClosedMap_iff_kernImage.mp hf hAo
  have hKU : K ⊆ U := Set.subset_kernImage_iff.mpr (subset_closure.trans hinside)
  have hpre : f ⁻¹' U ⊆ A := Set.preimage_kernImage.l_u_le A
  have hu : (u : AddCircle p) ∉ A :=
    (hi.mem_image_iff Ioo_subset_Icc_self (left_mem_Icc.mpr huv.le)).not.mpr left_notMem_Ioo
  have hv : (v : AddCircle p) ∉ A :=
    (hi.mem_image_iff Ioo_subset_Icc_self (right_mem_Icc.mpr huv.le)).not.mpr right_notMem_Ioo
  refine ⟨u, v, huv, hi, U, hUo, hKU, fun h ↦ hu (hpre h), fun h ↦ hv (hpre h), ?_⟩
  rw [← Set.image_preimage_eq_range_inter, image_comp]
  exact image_mono (hpre.trans (image_mono Ioo_subset_Icc_self))

end TauCeti.AddCircle

/-- The two half-circles from `0` to its antipode meet only in these two points. For `p = 0` they
are both reduced to the point `0`. -/
theorem AddCircle.image_Icc_inter_image_neg_Icc {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {p : 𝕜} (hp : 0 ≤ p) :
    (fun s : 𝕜 => (s : AddCircle p)) '' Icc 0 (p / 2) ∩
      (fun s : 𝕜 => -(s : AddCircle p)) '' Icc 0 (p / 2) = {0, ((p / 2 : 𝕜) : AddCircle p)} := by
  have h0 : (0 : 𝕜) ∈ Icc 0 (p / 2) := left_mem_Icc.2 (by positivity)
  have h1 : p / 2 ∈ Icc 0 (p / 2) := right_mem_Icc.2 (by positivity)
  have hneg : -((p / 2 : 𝕜) : AddCircle p) = (p / 2 : 𝕜) := by
    rw [← coe_neg, coe_neg_period_div_two]
  refine Subset.antisymm ?_ (pair_subset ⟨⟨0, h0, by simp⟩, 0, h0, by simp⟩
    ⟨⟨_, h1, rfl⟩, _, h1, hneg⟩)
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
  have hts : ((t + s : 𝕜) : AddCircle p) = (0 : 𝕜) := by
    rw [coe_add, coe_zero, ← neg_eq_iff_add_eq_zero]
    exact hst
  -- `t + s` lies in `[0, p]` and vanishes on the circle, so it is `0` or `p`
  rcases (add_le_add ht.2 hs.2).lt_or_eq with h | h
  · have hts' : t + s = 0 := eq_of_coe_eq_of_abs_sub_lt hts <| by
      rwa [sub_zero, abs_of_nonneg (add_nonneg ht.1 hs.1), ← add_halves p]
    have hs' : s = 0 := by grind
    simp [hs']
  · have hs' : s = p / 2 := by grind
    simp [hs']
