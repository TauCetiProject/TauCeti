/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Adjoining limit points to a space

Let `M` be a topological space and let `N i` be filters on `M`. The space
`TauCeti.AdjoinPoints N` is `M` together with one new point for each `i`, to which `N i` converges:
a set is open if its trace on `M` is open and belongs to `N i` whenever the set contains the `i`-th
new point. For one filter, the cocompact one, this is the one-point compactification. For several
filters it is the construction by which spaces of trajectories are compactified: the new points are
the broken trajectories, and `N i` consists of the sets containing all trajectories close to the
`i`-th one.

A map out of the space is continuous exactly when its restriction to `M` is continuous and
converges along each `N i` to the value at the `i`-th new point
(`TauCeti.AdjoinPoints.continuous_iff`), and the new points form a closed set
(`TauCeti.AdjoinPoints.isClosed_range_point`). If each `N i` has a basis of open sets, in the form
that it contains the interiors of its members, then

* the neighbourhoods of the `i`-th new point are the sets which contain it and whose trace on `M`
  belongs to `N i` (`TauCeti.AdjoinPoints.nhds_point`);
* the space is Hausdorff if `M` is, the filters are pairwise disjoint and each of them is disjoint
  from the neighbourhood filters of `M` (`TauCeti.AdjoinPoints.t2Space`);
* the space is compact if there are finitely many new points and removing from `M` an open member of
  each `N i` always leaves a compact set (`TauCeti.AdjoinPoints.compactSpace`);
* if the space is Hausdorff and `N i` is the filter of the sets containing the end of an injective
  continuous ray `(a, ∞) → M`, the `i`-th new point has a neighbourhood homeomorphic to `[0, 1)`,
  with the new point at `0` (`TauCeti.AdjoinPoints.exists_homeomorph_Ico_of_map_atTop_eq`).

## Main definitions

* `TauCeti.AdjoinPoints`: the space `M` with a new point for each filter of a family.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {M ι : Type*}

/-- The space obtained from `M` by adjoining, for each filter `N i` of a family, a point to which
`N i` converges. -/
inductive AdjoinPoints (N : ι → Filter M) : Type _
  /-- The points of `M`. -/
  | of (m : M) : AdjoinPoints N
  /-- The new points. -/
  | point (i : ι) : AdjoinPoints N

namespace AdjoinPoints

variable {N : ι → Filter M}

theorem of_injective : Function.Injective (of : M → AdjoinPoints N) := fun _ _ h ↦ of.inj h

theorem point_injective : Function.Injective (point : ι → AdjoinPoints N) :=
  fun _ _ h ↦ point.inj h

/-- The points that are not new are those of `M`. -/
@[simp]
theorem compl_range_point : (range (point : ι → AdjoinPoints N))ᶜ = range of := by
  ext (m | i) <;> simp

/-- The points not in `M` are the new points. -/
@[simp]
theorem compl_range_of : (range (of : M → AdjoinPoints N))ᶜ = range point := by
  rw [← compl_range_point, compl_compl]

variable [TopologicalSpace M]

/-- A set is open if its trace on `M` is open and belongs to `N i` whenever the set contains the
`i`-th new point. -/
instance : TopologicalSpace (AdjoinPoints N) where
  IsOpen U := IsOpen (of ⁻¹' U) ∧ ∀ i, point i ∈ U → of ⁻¹' U ∈ N i
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ univ_mem⟩
  isOpen_inter _ _ hU hW := ⟨hU.1.inter hW.1, fun i hi ↦ inter_mem (hU.2 i hi.1) (hW.2 i hi.2)⟩
  isOpen_sUnion s hs := by
    refine ⟨?_, fun i ⟨U, hU, hi⟩ ↦
      mem_of_superset ((hs U hU).2 i hi) (preimage_mono (subset_sUnion_of_mem hU))⟩
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hU ↦ (hs U hU).1

theorem isOpen_iff {U : Set (AdjoinPoints N)} :
    IsOpen U ↔ IsOpen (of ⁻¹' U) ∧ ∀ i, point i ∈ U → of ⁻¹' U ∈ N i :=
  Iff.rfl

/-- The space `M` is an open subspace. -/
theorem isOpenEmbedding_of : IsOpenEmbedding (of : M → AdjoinPoints N) :=
  .of_continuous_injective_isOpenMap (continuous_def.2 fun _ hU ↦ (isOpen_iff.1 hU).1) of_injective
    fun U hU ↦
      isOpen_iff.2 ⟨by rwa [preimage_image_eq _ of_injective], fun i ⟨_, _, h⟩ ↦ by cases h⟩

/-- The new points form a closed set. -/
theorem isClosed_range_point : IsClosed (range (point : ι → AdjoinPoints N)) := by
  rw [← isOpen_compl_iff, compl_range_point]
  exact isOpenEmbedding_of.isOpen_range

/-- The filter `N i` converges to the `i`-th new point. -/
theorem tendsto_of_nhds_point (i : ι) : Tendsto of (N i) (𝓝 (point i : AdjoinPoints N)) :=
  fun _ hs ↦
    have ⟨_, hU, hUo, hi⟩ := mem_nhds_iff.1 hs
    mem_of_superset ((isOpen_iff.1 hUo).2 i hi) (preimage_mono hU)

/-- **Universal property.** A map out of the space is continuous exactly when its restriction to `M`
is continuous and converges along each filter `N i` to its value at the `i`-th new point. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : AdjoinPoints N → Y} :
    Continuous f ↔ Continuous (f ∘ of) ∧ ∀ i, Tendsto (f ∘ of) (N i) (𝓝 (f (point i))) :=
  ⟨fun hf ↦ ⟨hf.comp isOpenEmbedding_of.continuous, fun i ↦
    (hf.tendsto _).comp (tendsto_of_nhds_point i)⟩, fun ⟨hc, ht⟩ ↦ continuous_def.2 fun _ hV ↦
    isOpen_iff.2 ⟨hV.preimage hc, fun i hi ↦ ht i (hV.mem_nhds hi)⟩⟩

/-- An open member of `N i` together with the `i`-th new point is open. -/
theorem isOpen_insert_point {i : ι} {U : Set M} (hU : IsOpen U) (hUi : U ∈ N i) :
    IsOpen (insert (point i) (of '' U) : Set (AdjoinPoints N)) := by
  have h : of ⁻¹' (insert (point i) (of '' U) : Set (AdjoinPoints N)) = U := by ext; simp
  refine isOpen_iff.2 ⟨by rwa [h], fun j hj ↦ ?_⟩
  obtain rfl : j = i := by simpa using hj
  rwa [h]

/-- If `N i` contains the interiors of its members, a neighbourhood of the `i`-th new point is a set
that contains it and whose trace on `M` belongs to `N i`. -/
theorem nhds_point {i : ι} (hN : ∀ s ∈ N i, interior s ∈ N i) :
    𝓝 (point i : AdjoinPoints N) = pure (point i) ⊔ map of (N i) := by
  refine le_antisymm (fun s ⟨hi, hs⟩ ↦ ?_) (sup_le (pure_le_nhds _) (tendsto_of_nhds_point i))
  refine mem_of_superset ((isOpen_insert_point isOpen_interior (hN _ hs)).mem_nhds
    (mem_insert _ _)) (insert_subset hi ?_)
  exact image_subset_iff.2 interior_subset

omit [TopologicalSpace M] in
/-- The `i`-th new point is separated from the limits along filters on `M`. -/
private theorem disjoint_pure_point_map_of (i : ι) (l : Filter M) :
    Disjoint (pure (point i : AdjoinPoints N)) (map of l) :=
  disjoint_of_disjoint_of_mem (disjoint_singleton_left.2 (by simp)) (mem_pure.2 rfl) range_mem_map

/-- The space is Hausdorff if `M` is, each filter `N i` contains the interiors of its members, the
filters `N i` are pairwise disjoint, and each of them is disjoint from the neighbourhood filters of
`M`. -/
theorem t2Space [T2Space M] (hN : ∀ i, ∀ s ∈ N i, interior s ∈ N i)
    (hdisj : Pairwise (Function.onFun Disjoint N)) (hnhds : ∀ i m, Disjoint (N i) (𝓝 m)) :
    T2Space (AdjoinPoints N) := by
  have hpt (i : ι) (m : M) : Disjoint (𝓝 (point i : AdjoinPoints N)) (𝓝 (of m)) := by
    rw [nhds_point (hN i), ← isOpenEmbedding_of.map_nhds_eq, disjoint_sup_left]
    exact ⟨disjoint_pure_point_map_of i _, (disjoint_map of_injective).2 (hnhds i m)⟩
  refine t2Space_iff_disjoint_nhds.2 ?_
  rintro (m | i) (m' | j) h
  · rw [← isOpenEmbedding_of.map_nhds_eq, ← isOpenEmbedding_of.map_nhds_eq,
      disjoint_map of_injective]
    exact disjoint_nhds_nhds.2 fun h' ↦ h (h' ▸ rfl)
  · exact (hpt j m).symm
  · exact hpt i m'
  · have hij : i ≠ j := fun h' ↦ h (h' ▸ rfl)
    rw [nhds_point (hN i), nhds_point (hN j), disjoint_sup_left, disjoint_sup_right,
      disjoint_sup_right, disjoint_map of_injective]
    exact ⟨⟨disjoint_pure_pure.2 h, disjoint_pure_point_map_of i _⟩,
      (disjoint_pure_point_map_of j _).symm, hdisj hij⟩

/-- The space is compact if there are finitely many new points and the complement in `M` of a union
of open members of the filters `N i`, one of each, is always compact. -/
theorem compactSpace [Finite ι]
    (h : ∀ U : ι → Set M, (∀ i, IsOpen (U i)) → (∀ i, U i ∈ N i) → IsCompact (⋃ i, U i)ᶜ) :
    CompactSpace (AdjoinPoints N) := by
  refine ⟨isCompact_of_finite_subcover fun {κ} W hW hcov ↦ ?_⟩
  -- One set of the cover for each new point leaves a compact subset of `M`.
  choose k hk using fun i ↦ mem_iUnion.1 (hcov (mem_univ (point i : AdjoinPoints N)))
  have hC := (h (fun i ↦ of ⁻¹' W (k i)) (fun i ↦ (isOpen_iff.1 (hW (k i))).1)
    fun i ↦ (isOpen_iff.1 (hW (k i))).2 i (hk i)).image (isOpenEmbedding_of (N := N)).continuous
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover W hW ((subset_univ _).trans hcov)
  classical
  refine ⟨t ∪ (finite_range k).toFinset, ?_⟩
  rintro (m | i) -
  · by_cases hm : ∃ i, of m ∈ W (k i)
    · obtain ⟨i, hi⟩ := hm
      exact mem_biUnion (by simp) hi
    · obtain ⟨j, hj, hmj⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem of (by simpa using hm)))
      exact mem_biUnion (by simp [Finset.mem_coe.1 hj]) hmj
  · exact mem_biUnion (by simp) (hk i)

/-- A local model of `M` at `m` is one of the larger space. -/
theorem exists_nhds_homeomorph_of_chartedSpace {E : Type*} [TopologicalSpace E] [ChartedSpace E M]
    (m : M) :
    ∃ S ∈ 𝓝 (of m : AdjoinPoints N), ∃ V : Set E, IsOpen V ∧ Nonempty (V ≃ₜ S) :=
  ⟨of '' (chartAt E m).source,
    isOpenEmbedding_of.isOpenMap.image_mem_nhds (chart_source_mem_nhds E m), (chartAt E m).target,
    (chartAt E m).open_target, ⟨(chartAt E m).toHomeomorphSourceTarget.symm.trans
      (isOpenEmbedding_of.isEmbedding.homeomorphImage _)⟩⟩

section Ray

variable {i : ι} {a : ℝ} {g : Ioi a → M}

variable (N i g) in
/-- The ray `g` parametrized by `t ↦ a + t⁻¹` for `t > 0`, and the new point for `t ≤ 0`. -/
private noncomputable def reparamRay (t : ℝ) : AdjoinPoints N :=
  if ht : 0 < t then of (g ⟨a + t⁻¹, lt_add_of_pos_right a (inv_pos.2 ht)⟩) else point i

omit [TopologicalSpace M] in
private theorem reparamRay_of_pos {t : ℝ} (ht : 0 < t) :
    reparamRay N i g t = of (g ⟨a + t⁻¹, lt_add_of_pos_right a (inv_pos.2 ht)⟩) :=
  dite_eq_left ht

omit [TopologicalSpace M] in
private theorem reparamRay_of_not_pos {t : ℝ} (ht : ¬ 0 < t) : reparamRay N i g t = point i :=
  dite_eq_right ht

omit [TopologicalSpace M] in
private theorem injOn_reparamRay (hinj : Function.Injective g) :
    InjOn (reparamRay N i g) (Ici 0) := by
  intro s hs t ht hst
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs <;> rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
  · rfl
  · rw [reparamRay_of_not_pos (lt_irrefl 0), reparamRay_of_pos ht] at hst
    cases hst
  · rw [reparamRay_of_not_pos (lt_irrefl 0), reparamRay_of_pos hs] at hst
    cases hst
  · rw [reparamRay_of_pos hs, reparamRay_of_pos ht] at hst
    exact inv_injective (add_left_cancel (Subtype.ext_iff.1 (hinj (of_injective hst))))

private theorem continuous_reparamRay (hN : ∀ s ∈ N i, interior s ∈ N i) (hg : Continuous g)
    (hgN : map g atTop = N i) : Continuous (reparamRay N i g) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : 0 < t
  · refine ContinuousOn.continuousAt (s := Ioi 0) ?_ (Ioi_mem_nhds ht)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hr : Continuous fun s : Ioi (0 : ℝ) ↦
        (⟨a + s.val⁻¹, lt_add_of_pos_right a (inv_pos.2 s.property)⟩ : Ioi a) :=
      (continuous_const.add (continuous_subtypeVal.inv₀ fun s ↦ s.property.ne')).subtype_mk _
    exact (isOpenEmbedding_of.continuous.comp (hg.comp hr)).congr fun s ↦
      (reparamRay_of_pos s.property).symm
  · -- Near `t ≤ 0` the parameters are nonpositive or far out on the ray.
    rw [ContinuousAt, reparamRay_of_not_pos ht, nhds_point hN, ← hgN]
    intro S hS
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hS.2
    have hab : 0 < b.val - a := sub_pos.2 b.property
    rw [mem_map]
    filter_upwards [Iio_mem_nhds ((not_lt.1 ht).trans_lt (inv_pos.2 hab))] with s hs
    by_cases hs₀ : 0 < s
    · have h := (lt_inv_comm₀ hs₀ hab).1 hs
      rw [mem_preimage, reparamRay_of_pos hs₀]
      exact hb _ (Subtype.coe_le_coe.1 (by linarith))
    · rw [mem_preimage, reparamRay_of_not_pos hs₀]
      exact hS.1

/-- **The end of a ray closes up to a half-open interval.** Suppose that the space is Hausdorff and
that `N i` contains the interiors of its members. If `N i` is the filter of the sets containing the
end of an injective continuous ray `g : (a, ∞) → M`, then the `i`-th new point has a neighbourhood
homeomorphic to `[0, 1)`, with the new point at `0`. -/
theorem exists_homeomorph_Ico_of_map_atTop_eq [T2Space (AdjoinPoints N)]
    (hN : ∀ s ∈ N i, interior s ∈ N i) (hg : Continuous g) (hinj : Function.Injective g)
    (hgN : map g atTop = N i) :
    ∃ S ∈ 𝓝 (point i : AdjoinPoints N), ∃ e : Ico (0 : ℝ) 1 ≃ₜ S,
      (e ⟨0, left_mem_Ico.2 one_pos⟩ : AdjoinPoints N) = point i := by
  -- The parameter interval `[0, 1]` is compact, so the reparametrized ray is an embedding there.
  let f := reparamRay N i g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
  have hf : IsClosedEmbedding f :=
    ((continuous_reparamRay hN hg hgN).comp continuous_subtypeVal).isClosedEmbedding
      fun s t h ↦ Subtype.ext (injOn_reparamRay hinj s.property.1 t.property.1 h)
  have hi : IsEmbedding (inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)) :=
    .inclusion _
  have hemb := hf.isEmbedding.comp hi
  have hfi (t : Ico (0 : ℝ) 1) : (f ∘ inclusion Ico_subset_Icc_self) t = reparamRay N i g t := by
    simp only [f, Function.comp_apply]
  have h₀ : (f ∘ inclusion Ico_subset_Icc_self) ⟨0, left_mem_Ico.2 one_pos⟩ = point i :=
    (hfi _).trans (reparamRay_of_not_pos (lt_irrefl 0))
  refine ⟨_, ?_, hemb.toHomeomorph, (hemb.toHomeomorph_apply_coe _).trans h₀⟩
  rw [nhds_point hN, ← hgN]
  refine ⟨⟨_, h₀⟩, mem_map.2 (mem_map.2 ?_)⟩
  filter_upwards [Ioi_mem_atTop (⟨a + 1, lt_add_one a⟩ : Ioi a)] with R hR
  have hR₁ : 1 < R.val - a := lt_sub_iff_add_lt'.2 (Subtype.coe_lt_coe.2 hR)
  have hR₀ := inv_pos.2 (one_pos.trans hR₁)
  refine ⟨⟨(R.val - a)⁻¹, hR₀.le, inv_lt_one_of_one_lt₀ hR₁⟩, (hfi _).trans ?_⟩
  rw [reparamRay_of_pos hR₀]
  exact congrArg (fun R ↦ of (g R)) (Subtype.ext (by simp))

end Ray

end AdjoinPoints

end TauCeti
