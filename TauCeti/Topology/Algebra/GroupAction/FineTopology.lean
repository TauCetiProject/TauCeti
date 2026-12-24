/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The fine topology on a group acting by homeomorphisms

Let a group `G` act by homeomorphisms on a metrizable space `X`. For an open neighbourhood `U` of
the diagonal of `X × X`, let `N(U)` be the set of the elements `g` whose graph `{(x, g • x)}` lies
in `U`. When `X` is not compact, `U` may shrink towards the diagonal at infinity, so that `N(U)`
controls `g` more and more tightly there. This file shows that the `N(U)` are a basis of
neighbourhoods of the identity for a group topology on `G`, the **fine topology**
(`TauCeti.MulAction.fineGroupTopology`). For the homeomorphism group of `X` it is the fine, or
strong, `C⁰` topology.

The point that needs a metric is that every `U` contains the square `V ○ V` of another
neighbourhood `V`: if `r x` is the distance of `(x, x)` to the complement of `U`, then `r` is
`1`-Lipschitz, and `V = {(x, y) | d(x, y) < r x / 3}` works.

The use of the fine topology is that it sees the support of an element. An element is supported in
a compact set `K` when it fixes every point outside `K`.

* A family of elements supported in one compact set, whose action is jointly continuous, is
  continuous for the fine topology
  (`TauCeti.MulAction.continuous_fineGroupTopology_of_forall_mem_fixingSubgroup`).
* Conversely, on a σ-compact locally compact `X`, **a set of compactly supported elements which is
  compact for the fine topology is supported in one compact set**
  (`TauCeti.MulAction.exists_isCompact_subset_fixingSubgroup`). Otherwise there would be elements
  `g_n` of the set moving points `x_n` that tend to infinity. The complement `U` of the closed
  discrete set of the `(x_n, g_n • x_n)` is a neighbourhood of the diagonal, and finitely many
  translates `N(U) h_i` cover the set. But `h_i` fixes `x_n` for large `n`, so `g_n ∉ N(U) h_i`.

So a group topology on compactly supported homeomorphisms or diffeomorphisms which is finer than
the fine topology has compact subsets, and in particular paths, of common compact support.

## References

* M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the strong topology).
-/

public section

open Filter Set Topology

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- Every open neighbourhood of the diagonal of a metrizable space contains the square of another
one. -/
private theorem exists_isOpen_diagonal_subset_forall_mem [TopologicalSpace.MetrizableSpace X]
    {U : Set (X × X)} (hU : IsOpen U) (hdU : diagonal X ⊆ U) :
    ∃ V : Set (X × X), IsOpen V ∧ diagonal X ⊆ V ∧
      ∀ x y z, (x, y) ∈ V → (y, z) ∈ V → (x, z) ∈ U := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain hUc | hUc := Uᶜ.eq_empty_or_nonempty
  · exact ⟨univ, isOpen_univ, subset_univ _, fun x y z _ _ ↦ by simp [compl_empty_iff.1 hUc]⟩
  let r : X → ℝ := fun x ↦ Metric.infDist (x, x) Uᶜ
  have hr (x : X) : 0 < r x :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (not_not_intro (hdU (mem_diagonal x)))
  have hrc : Continuous r :=
    (Metric.continuous_infDist_pt _).comp (continuous_id.prodMk continuous_id)
  -- `r` is `1`-Lipschitz, and the `r x`-ball about `x` lies in the fibre of `U`.
  have hrl (x y : X) : r y ≤ r x + dist x y := by
    refine (Metric.infDist_le_infDist_add_dist (y := (x, x))).trans_eq ?_
    rw [Prod.dist_eq, max_self, dist_comm]
  have hrU (x y : X) (h : dist x y < r x) : (x, y) ∈ U := by
    by_contra hxy
    refine (Metric.infDist_le_dist_of_mem (x := (x, x)) (mem_compl hxy)).not_gt ?_
    simpa [Prod.dist_eq] using h
  refine ⟨{p | dist p.1 p.2 < r p.1 / 3}, isOpen_lt continuous_dist
    ((hrc.comp continuous_fst).div_const 3), ?_, fun x y z hxy hyz ↦ hrU x z ?_⟩
  · rintro ⟨x, y⟩ (rfl : x = y)
    simpa using hr x
  · simp only [mem_ofPred_eq] at hxy hyz
    linarith [dist_triangle x y z, hrl x y, hr x]

variable [ContinuousConstSMul G X] [TopologicalSpace.MetrizableSpace X]

variable (G X) in
/-- The sets `N(U) = {g | ∀ x, (x, g • x) ∈ U}`, for `U` an open neighbourhood of the diagonal, as
a basis of neighbourhoods of the identity. -/
@[instance_reducible]
private def fineFilterBasis : GroupFilterBasis G where
  sets := {N | ∃ U : Set (X × X), IsOpen U ∧ diagonal X ⊆ U ∧ N = {g | ∀ x, (x, g • x) ∈ U}}
  nonempty := ⟨_, univ, isOpen_univ, subset_univ _, rfl⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, hdU, rfl⟩ ⟨V, hV, hdV, rfl⟩
    exact ⟨_, ⟨U ∩ V, hU.inter hV, subset_inter hdU hdV, rfl⟩,
      fun g hg ↦ ⟨fun x ↦ (hg x).1, fun x ↦ (hg x).2⟩⟩
  one' := by
    rintro _ ⟨U, -, hdU, rfl⟩ x
    exact hdU (one_smul G x).symm
  mul' := by
    rintro _ ⟨U, hU, hdU, rfl⟩
    obtain ⟨V, hV, hdV, hVU⟩ := exists_isOpen_diagonal_subset_forall_mem hU hdU
    refine ⟨_, ⟨V, hV, hdV, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, h, hh, rfl⟩ x
    exact hVU _ _ _ (hh x) (by simpa only [mul_smul] using hg (h • x))
  inv' := by
    rintro _ ⟨U, hU, hdU, rfl⟩
    refine ⟨_, ⟨Prod.swap ⁻¹' U, hU.preimage continuous_swap, ?_, rfl⟩, fun g hg x ↦ ?_⟩
    · rintro ⟨x, y⟩ (rfl : x = y)
      exact hdU (mem_diagonal x)
    · simpa using hg (g⁻¹ • x)
  conj' := by
    rintro g₀ _ ⟨U, hU, hdU, rfl⟩
    refine ⟨_, ⟨(fun p : X × X ↦ (g₀ • p.1, g₀ • p.2)) ⁻¹' U, hU.preimage (by fun_prop), ?_, rfl⟩,
      fun g hg x ↦ ?_⟩
    · rintro ⟨x, y⟩ (rfl : x = y)
      exact hdU (mem_diagonal (g₀ • x))
    · simpa [mul_smul] using hg (g₀⁻¹ • x)

variable (G X) in
/-- The **fine topology** on a group `G` acting by homeomorphisms on a metrizable space `X`: the
group topology in which the sets `{g | ∀ x, (x, g • x) ∈ U}`, for `U` an open neighbourhood of the
diagonal of `X × X`, are a basis of neighbourhoods of the identity
(`TauCeti.MulAction.hasBasis_nhds_one_fineGroupTopology`). -/
def fineGroupTopology : GroupTopology G where
  toTopologicalSpace := (fineFilterBasis G X).topology
  toIsTopologicalGroup := (fineFilterBasis G X).isTopologicalGroup

/-- The elements whose graph lies in a given open neighbourhood of the diagonal form a basis of
neighbourhoods of the identity for the fine topology. -/
theorem hasBasis_nhds_one_fineGroupTopology :
    (@nhds G (fineGroupTopology G X).toTopologicalSpace 1).HasBasis
      (fun U : Set (X × X) ↦ IsOpen U ∧ diagonal X ⊆ U) fun U ↦ {g | ∀ x, (x, g • x) ∈ U} := by
  refine ⟨fun N ↦ ((fineFilterBasis G X).nhds_one_hasBasis.mem_iff).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨U, hU, hdU, rfl⟩, hN⟩
    exact ⟨U, ⟨hU, hdU⟩, hN⟩
  · rintro ⟨U, ⟨hU, hdU⟩, hN⟩
    exact ⟨_, ⟨U, hU, hdU, rfl⟩, hN⟩

/-- **Families with common compact support are continuous for the fine topology.** Let `h` be a
homomorphism from a topological group `A` to `G`. If every `h a` fixes the points outside one
compact set `K`, and `(a, x) ↦ h a • x` is continuous, then `h` is continuous for the fine topology
on `G`. -/
theorem continuous_fineGroupTopology_of_forall_mem_fixingSubgroup {A : Type*} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {h : A →* G} {K : Set X} (hK : IsCompact K)
    (hhK : ∀ a, h a ∈ fixingSubgroup G Kᶜ) (hc : Continuous fun q : A × X ↦ h q.1 • q.2) :
    Continuous[_, (fineGroupTopology G X).toTopologicalSpace] h := by
  let := (fineGroupTopology G X).toTopologicalSpace
  have := (fineGroupTopology G X).toIsTopologicalGroup
  refine continuous_of_continuousAt_one h ?_
  rw [ContinuousAt, map_one, hasBasis_nhds_one_fineGroupTopology.tendsto_right_iff]
  rintro U ⟨hU, hdU⟩
  -- Only the points of `K` matter, and there the tube lemma applies.
  have hev : ∀ᶠ a in 𝓝 (1 : A), ∀ x ∈ K, (x, h a • x) ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦
      (hU.preimage (continuous_snd.prodMk hc)).mem_nhds
        (hdU (by simp : (x, h 1 • x) ∈ diagonal X))
  filter_upwards [hev] with a ha x
  by_cases hx : x ∈ K
  · exact ha x hx
  · rw [(mem_fixingSubgroup_iff G).1 (hhK a) x hx]
    exact hdU (mem_diagonal x)

/-- **Compact sets of compactly supported elements have common compact support.** Let `X` be
σ-compact and locally compact, and let `C` be a set of elements of `G`, each fixing the points
outside some compact set. If `C` is compact for the fine topology, then one compact set `K` works
for all the elements of `C`. -/
theorem exists_isCompact_subset_fixingSubgroup [SigmaCompactSpace X] [WeaklyLocallyCompactSpace X]
    {C : Set G} (hC : @IsCompact G (fineGroupTopology G X).toTopologicalSpace C)
    (hsupp : ∀ g ∈ C, ∃ K : Set X, IsCompact K ∧ g ∈ fixingSubgroup G Kᶜ) :
    ∃ K : Set X, IsCompact K ∧ C ⊆ fixingSubgroup G Kᶜ := by
  let := (fineGroupTopology G X).toTopologicalSpace
  have := (fineGroupTopology G X).toIsTopologicalGroup
  let e := CompactExhaustion.choice X
  by_contra! hno
  -- Elements `g n` of `C` moving points `x n` outside the `n`th compact set of an exhaustion.
  have hmove (n : ℕ) : ∃ g ∈ C, ∃ x ∉ e n, g • x ≠ x := by
    obtain ⟨g, hg, hgn⟩ := not_subset.1 (hno (e n) (e.isCompact n))
    simp only [SetLike.mem_coe, mem_fixingSubgroup_iff, not_forall] at hgn
    obtain ⟨x, hx, hgx⟩ := hgn
    exact ⟨g, hg, x, hx, hgx⟩
  choose g hgC x hx hgx using hmove
  -- The points `(x n, g n • x n)` form a closed set missing the diagonal.
  have hlf : LocallyFinite fun n ↦ ({x n} : Set X) := fun y ↦ by
    obtain ⟨m, hm⟩ := e.exists_mem_nhds y
    refine ⟨e m, hm, (finite_lt_nat m).subset ?_⟩
    rintro n ⟨_, rfl, hn⟩
    exact not_le.1 fun hmn ↦ hx n (e.subset hmn hn)
  have hclosed : IsClosed (⋃ n, {(x n, g n • x n)} : Set (X × X)) :=
    ((hlf.preimage_continuous continuous_fst).subset fun n ↦ by
      simp).isClosed_iUnion fun n ↦ isClosed_singleton
  let N : Set G := {v | ∀ y, (y, v • y) ∈ (⋃ n, {(x n, g n • x n)} : Set (X × X))ᶜ}
  have hN : N ∈ 𝓝 (1 : G) := hasBasis_nhds_one_fineGroupTopology.mem_of_mem
    ⟨hclosed.isOpen_compl, by
    rintro ⟨y, z⟩ (rfl : y = z) hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 hn)
    exact hgx n (h₂.symm.trans h₁)⟩
  -- Finitely many right translates `N * h` with `h ∈ C` cover `C`.
  obtain ⟨t, htC, hCt⟩ := hC.elim_nhds_subcover (fun h ↦ (fun v ↦ v * h⁻¹) ⁻¹' N) fun h _ ↦
    (continuous_mul_const h⁻¹).continuousAt.preimage_mem_nhds (by simpa using hN)
  choose! L hL hLfix using hsupp
  obtain ⟨n, hn⟩ := e.exists_superset_of_isCompact
    (t.isCompact_biUnion fun h hh ↦ hL h (htC h hh))
  obtain ⟨h, hht, hgh⟩ := mem_iUnion₂.1 (hCt (hgC n))
  -- The translating element `h` fixes `x n`, so `g n * h⁻¹` sends `x n` to `g n • x n`.
  have hfix : h • x n = x n := (mem_fixingSubgroup_iff G).1 (hLfix h (htC h hht)) (x n)
    fun hxL ↦ hx n (hn (mem_biUnion hht hxL))
  refine hgh (x n) (mem_iUnion.2 ⟨n, ?_⟩)
  rw [mem_singleton_iff, mul_smul, inv_smul_eq_iff.2 hfix.symm]

end TauCeti.MulAction
