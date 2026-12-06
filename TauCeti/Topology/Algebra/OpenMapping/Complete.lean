/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Sequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# Removing the closure from Henkel's approximation

The Baire step of Henkel's open mapping theorem produces a point of `closure (f '' U)`, not of
`f '' U`, and every step after it inherits that closure. This file removes it: over a complete
first-countable uniform additive group, a point of `closure (f '' V 2)` really is the image of
a point of `V 0` (along an antitone basis `V` of neighbourhoods of zero satisfying
`V (n + 1) + V (n + 1) ⊆ V n`). When `M` also has an antitone basis of open subgroups at zero,
the same conclusion holds directly on `V 0` (`TauCeti.mem_image_of_mem_closure_image`).

Three ingredients meet here, and each supplies exactly one thing.

* The approximating sequence of `TauCeti/Topology/Algebra/OpenMapping/Sequence.lean` gives
  errors `x n ∈ V n` (or `V (n + 2)`) whose partial sums leave a residual in
  `closure (f '' V (n + 1))` (or `closure (f '' V (n + 3))`).
* Completeness turns those errors into a convergent sequence of partial sums: either by
  summability in the nonarchimedean case, or because the partial sums are Cauchy for the uniform
  structure via `V (n + 1) + V (n + 1) ⊆ V n`.
* Regularity of the target sends the residuals to zero. Continuity controls `f '' V (n + 1)`
  and never its closure, so it cannot do this alone; what does it is that a neighbourhood of
  zero in `N` contains the closure of a neighbourhood (`hasBasis_nhds_closure`).

When `M` is first countable, such an antitone basis exists
(`IsTopologicalAddGroup.exists_antitone_basis_nhds_zero`), and the closure step alone makes the
map open: if the closure of the image of every neighbourhood of zero is a neighbourhood of zero,
then so is the image itself (`TauCeti.isOpenMap_of_closure_image_mem_nhds`).

## Main results

* `TauCeti.mem_image_of_mem_closure_image`: `closure (f '' V 0) ⊆ f '' V 0`, in the presence of
  a basis of subgroups, completeness, and the neighbourhood hypothesis the Baire step supplies.
* `TauCeti.mem_image_of_mem_closure_image_of_add_subset`: `closure (f '' V 2) ⊆ f '' V 0` along
  an antitone basis of zero-neighbourhoods with `V (n + 1) + V (n + 1) ⊆ V n`.
* `TauCeti.isOpenMap_of_closure_image_mem_nhds`: an additive map continuous at zero out of a
  complete first-countable uniform additive group is open once the closures of the images of
  neighbourhoods of zero are neighbourhoods of zero.

## References

* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
* N. Bourbaki, *Topological Vector Spaces*, Chapter I, §3, Theorem 1 (Banach–Schauder open mapping
  theorem for Fréchet spaces).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.11.
-/

public section

open Filter Topology
open scoped Pointwise Uniformity

namespace TauCeti

variable {M N : Type*} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N]

/-- **Henkel's approximation converges.** Let `V` be an antitone basis of subgroups at zero in a
complete group `M`, let `f : M → N` be an additive map continuous at zero, and suppose each
`closure (f '' V (n + 1))` is a neighbourhood of zero — which is what the Baire step of Henkel's
theorem provides. Then every point of `closure (f '' V 0)` is already the image of a point of
`V 0`.

`M` is not assumed nonarchimedean: a basis of subgroups at zero is exactly that condition, and
the proof reconstructs the instance from `hV`. `N` need not be commutative, and separation of it
is used only to identify the two limits of the partial sums. -/
theorem mem_image_of_mem_closure_image {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (hf : ContinuousAt (f : M → N) 0) {V : ℕ → AddSubgroup M}
    (hV : (𝓝 (0 : M)).HasAntitoneBasis fun n ↦ (V n : Set M))
    (hVN : ∀ n, closure ((f : M → N) '' (V (n + 1) : Set M)) ∈ 𝓝 (0 : N))
    {y : N} (hy : y ∈ closure ((f : M → N) '' (V 0 : Set M))) :
    y ∈ (f : M → N) '' (V 0 : Set M) := by
  have hf' : Continuous (f : M → N) := continuous_of_continuousAt_zero f hf
  obtain ⟨x, hxV, hxres⟩ :=
    exists_seq_mem_and_sub_sum_mem f (fun n ↦ (V n : Set M)) hVN hy
  -- A basis of subgroups at zero *is* nonarchimedeanness, so the instance need not be assumed.
  have : NonarchimedeanAddGroup M :=
    ⟨fun U hU ↦ by
      obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.mp hU
      exact ⟨⟨V n, (V n).isOpen_of_mem_nhds (hV.toHasBasis.mem_of_mem trivial)⟩, hn⟩⟩
  -- The errors tend to zero along the basis, so in a complete group they are summable.
  have hsummable : Summable x :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by rw [Nat.cofinite_eq_atTop]; exact hV.tendsto hxV)
  -- Their sum stays in `V 0`: an open subgroup is closed, and every error lies in it.
  refine ⟨∑' n, x n, tsum_mem ((V 0).isClosed_of_isOpen
    ((V 0).isOpen_of_mem_nhds (hV.toHasBasis.mem_of_mem trivial)))
    (fun n ↦ hV.antitone (Nat.zero_le n) (hxV n)), ?_⟩
  -- The partial sums have two limits under `f`: its value at the sum, and `y`.
  have hpart : Tendsto (fun n ↦ (f : M → N) (∑ i ∈ Finset.range (n + 1), x i)) atTop
      (𝓝 ((f : M → N) (∑' n, x n))) :=
    ((hf'.tendsto _).comp hsummable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique hpart ?_
  -- The residuals tend to zero: the sets holding them shrink because `N` is regular.
  have hres : Tendsto (fun n ↦ y - (f : M → N) (∑ i ∈ Finset.range (n + 1), x i)) atTop
      (𝓝 (0 : N)) := by
    refine (hasBasis_nhds_closure (0 : N)).tendsto_right_iff.mpr fun U hU ↦ ?_
    have hpre : (f : M → N) ⁻¹' U ∈ 𝓝 (0 : M) :=
      hf (by rw [map_zero]; exact hU)
    obtain ⟨n₀, -, hn₀⟩ := hV.toHasBasis.mem_iff.mp hpre
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact closure_mono ((Set.image_mono
      ((hV.antitone (hn.trans (Nat.le_succ n))).trans hn₀)).trans
      (Set.image_preimage_subset _ _)) (hxres n)
  -- `-(y - f s) + y = f s` reassociates without commuting anything in `N`.
  simpa using hres.neg.add_const y

/-- **Removing the closure.** Let `V` be an antitone basis of neighbourhoods of zero in a complete
uniform additive group `M` with `V (n + 1) + V (n + 1) ⊆ V n`, as provided by
`IsTopologicalAddGroup.exists_antitone_basis_nhds_zero`.
If `f : M → N` is an additive homomorphism continuous at zero such that each
`closure (f '' V (n + 1))` is a neighbourhood of zero in `N`, then
`closure (f '' V 2) ⊆ f '' V 0`.

The sets `V n` need be neither closed nor symmetric: the partial sums of the approximating
sequence stay in `V 1`, so their limit lies in `closure (V 1) ⊆ V 1 + V 1 ⊆ V 0`. -/
theorem mem_image_of_mem_closure_image_of_add_subset {F : Type*} [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (hf : ContinuousAt (f : M → N) 0) {V : ℕ → Set M}
    (hV : (𝓝 (0 : M)).HasAntitoneBasis V) (hadd : ∀ n, V (n + 1) + V (n + 1) ⊆ V n)
    (hVN : ∀ n, closure ((f : M → N) '' V (n + 1)) ∈ 𝓝 (0 : N))
    {y : N} (hy : y ∈ closure ((f : M → N) '' V 2)) :
    y ∈ (f : M → N) '' V 0 := by
  have hf' : Continuous (f : M → N) := continuous_of_continuousAt_zero f hf
  obtain ⟨x, hxV, hxres⟩ :=
    exists_seq_mem_and_sub_sum_mem f (fun n ↦ V (n + 2)) (fun n ↦ hVN (n + 2)) hy
  let s : ℕ → M := fun n ↦ ∑ i ∈ Finset.range n, x i
  have hIco {m k : ℕ} (hmk : m ≤ k) : s k - s m ∈ V (m + 1) := by
    refine Nat.decreasingInduction' (fun j _ _ hj ↦ ?_) hmk ?_
    · have hsplit : s k - s j = x j + (s k - s (j + 1)) := by
        simp [s, Finset.sum_range_succ, sub_add_eq_sub_sub]
      rw [hsplit]
      exact hadd (j + 1) (Set.add_mem_add (hxV j) hj)
    · rw [sub_self]
      exact mem_of_mem_nhds (hV.mem (k + 1))
  -- The partial sums form a Cauchy sequence because `s k - s m ∈ V (m + 1)` for `m ≤ k`.
  have hcauchy : CauchySeq s :=
    hV.toHasBasis.uniformity_of_nhds_zero_swapped.cauchySeq_iff'.2 fun n _ ↦
      ⟨n, fun k hk ↦ hV.antitone (Nat.le_succ n) (hIco hk)⟩
  obtain ⟨x₀, hx₀⟩ := CompleteSpace.complete hcauchy
  -- Every partial sum lies in `V 1`, so the limit lies in `closure (V 1) ⊆ V 1 + V 1 ⊆ V 0`.
  have hx₀V : x₀ ∈ closure (V 1) :=
    mem_closure_of_tendsto hx₀
      (Eventually.of_forall fun n ↦ by simpa [s] using hIco (Nat.zero_le n))
  refine ⟨x₀, hadd 0 (closure_subset_add_right_of_mem_nhds_zero (V 1) (hV.mem 1) hx₀V), ?_⟩
  have hpart : Tendsto (fun n ↦ (f : M → N) (s (n + 1))) atTop (𝓝 ((f : M → N) x₀)) :=
    ((hf'.tendsto x₀).comp hx₀).comp (tendsto_add_atTop_nat 1)
  -- Residuals `y - f (s (n + 1))` lie in `closure (f '' V (n + 3))`, hence tend to zero.
  have hres : Tendsto (fun n ↦ y - (f : M → N) (s (n + 1))) atTop (𝓝 (0 : N)) := by
    refine (hasBasis_nhds_closure (0 : N)).tendsto_right_iff.2 fun U hU ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hV.mem_iff.1 (hf (by simpa using hU))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact closure_mono ((Set.image_mono ((hV.antitone (by omega)).trans hn₀)).trans
      (Set.image_preimage_subset _ _)) (hxres n)
  exact tendsto_nhds_unique hpart (by simpa using hres.neg.add_const y)

/-- **Openness from the closure step.** Let `f : M → N` be an additive map, continuous at zero,
out of a complete first-countable uniform additive group. If the closure of the image of every
neighbourhood of zero is a neighbourhood of zero, then `f` is open.

The hypothesis is what the Baire step of Henkel's theorem provides, and it can also be checked
directly by approximating a dense subset of a neighbourhood of zero in `N` with control. -/
theorem isOpenMap_of_closure_image_mem_nhds [(𝓝 (0 : M)).IsCountablyGenerated]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    (hfc : ContinuousAt (f : M → N) 0)
    (h : ∀ U ∈ 𝓝 (0 : M), closure ((f : M → N) '' U) ∈ 𝓝 (0 : N)) :
    IsOpenMap (f : M → N) := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.2 fun S hS ↦ ?_
  rw [Filter.mem_map] at hS
  obtain ⟨V, hV, hadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero M
  obtain ⟨n₀, hn₀⟩ := hV.mem_iff.1 hS
  -- Shift the basis so that its zeroth term already lies inside `f ⁻¹' S`.
  have hW : (𝓝 (0 : M)).HasAntitoneBasis fun n ↦ V (n₀ + n) :=
    hV.comp_mono (fun _ _ hab ↦ Nat.add_le_add_left hab _)
      (by simpa [Nat.add_comm] using tendsto_add_atTop_nat n₀)
  refine Filter.mem_of_superset (h (V (n₀ + 2)) (hW.mem 2)) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image_of_mem_closure_image_of_add_subset f hfc hW
    (fun n ↦ hadd (n₀ + n)) (fun n ↦ h (V (n₀ + (n + 1))) (hW.mem (n + 1))) hy
  exact hn₀ hx

end TauCeti

end
