/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Sequence
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# Removing the closure from Henkel's approximation

The Baire step of Henkel's open mapping theorem produces a point of `closure (f '' U)`, not of
`f '' U`, and every step after it inherits that closure. This file removes it in two settings:

* For a complete group with a basis of open subgroups at zero,
  `TauCeti.mem_image_of_mem_closure_image` shows that a point of `closure (f '' V 0)` really is
  the image of a point of `V 0`.
* For an arbitrary complete uniform additive group with a decreasing neighbourhood basis
  `V : ℕ → Set M` satisfying `V (n + 1) + V (n + 1) ⊆ V n`,
  `TauCeti.mem_image_closure_add_of_mem_closure_image` shows that every point of
  `closure (f '' V 0)` lies in `f '' closure (V 0 + V 0)`.

Three ingredients meet here, and each supplies exactly one thing.

* The approximating sequence of `TauCeti/Topology/Algebra/OpenMapping/Sequence.lean` gives
  errors `x n ∈ V n` whose partial sums leave a residual in `closure (f '' V (n + 1))`.
* Completeness turns those errors into an actual sum (along subgroups) or a convergent Cauchy
  sequence of partial sums (down a `V (n + 1) + V (n + 1) ⊆ V n` basis).
* Regularity of the target sends the residuals to zero. Continuity controls `f '' V (n + 1)`
  and never its closure, so it cannot do this alone; what does it is that a neighbourhood of
  zero in `N` contains the closure of a neighbourhood (`hasBasis_nhds_closure`).

When `M` is first countable, `IsTopologicalAddGroup.exists_antitone_basis_nhds_zero` supplies such
a basis without any nonarchimedean assumption, and the closure step alone makes the map open: if
the closure of the image of every neighbourhood of zero is a neighbourhood of zero, then so is the
image itself (`TauCeti.isOpenMap_of_closure_image_mem_nhds`).

## Main results

* `TauCeti.mem_image_of_mem_closure_image`: `closure (f '' V 0) ⊆ f '' V 0`, in the presence of
  a basis of subgroups, completeness, and the neighbourhood hypothesis the Baire step supplies.
* `TauCeti.mem_image_closure_add_of_mem_closure_image`: the uniform-group closure-removal step
  without nonarchimedeanness.
* `TauCeti.isOpenMap_of_closure_image_mem_nhds`: an additive map out of a complete
  first-countable uniform group is open once the closures of the images of neighbourhoods of
  zero are neighbourhoods of zero.

## References

* L. Henkel, *An Open Mapping Theorem for rings which have a zero sequence of units*,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647).
* `Mathlib/Topology/Algebra/IsUniformGroup/Basic.lean` (`QuotientGroup.completeSpace_right'`, for
  the decreasing induction on partial sums along an `exists_antitone_basis_nhds_zero` basis).
-/

public section

open Filter Pointwise Topology
open scoped Uniformity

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

/-- **Uniform closure-removal step.** Let `V : ℕ → Set M` be a decreasing neighbourhood basis of
zero in a complete uniform additive group `M` satisfying `V (n + 1) + V (n + 1) ⊆ V n`. If `f` is
an additive map continuous at zero and each `closure (f '' V (n + 1))` is a neighbourhood of zero,
then every point of `closure (f '' V 0)` is already the image of a point of `closure (V 0 + V 0)`.

No nonarchimedeanness is assumed on `M`; separation of `N` is used only to identify the limits of
the partial sums. -/
theorem mem_image_closure_add_of_mem_closure_image {F : Type*} [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (hf : ContinuousAt (f : M → N) 0) {V : ℕ → Set M}
    (hV : (𝓝 (0 : M)).HasAntitoneBasis V) (hVadd : ∀ n, V (n + 1) + V (n + 1) ⊆ V n)
    (hVN : ∀ n, closure ((f : M → N) '' V (n + 1)) ∈ 𝓝 (0 : N))
    {y : N} (hy : y ∈ closure ((f : M → N) '' V 0)) :
    y ∈ (f : M → N) '' closure (V 0 + V 0) := by
  have hf' : Continuous (f : M → N) := continuous_of_continuousAt_zero f hf
  obtain ⟨x, hxV, hxres⟩ := exists_seq_mem_and_sub_sum_mem f V hVN hy
  let s : ℕ → M := fun n ↦ ∑ i ∈ Finset.range n, x i
  have hsub : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → s n - s m ∈ V (m - 1) := by
    intro m n hm hmn
    refine Nat.decreasingInduction' (fun k _ hmk hk ↦ ?_) hmn ?_
    · have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (hm.trans hmk)
      have hdecomp : s n - s k = (s n - s (k + 1)) + x k := by
        simp [s, Finset.sum_range_succ]
        abel
      rw [hdecomp, ← hk1]
      exact hVadd (k - 1) ⟨_, by simpa [hk1] using hk, _, by simpa [hk1] using hxV k, rfl⟩
    · simpa using mem_of_mem_nhds (hV.mem _)
  have hmem0 : ∀ n : ℕ, s n ∈ V 0 + V 0 := by
    rintro (_ | n)
    · simpa [s] using ⟨0, mem_of_mem_nhds (hV.mem 0), 0, mem_of_mem_nhds (hV.mem 0), add_zero 0⟩
    · have hs1 : s (n + 1) = x 0 + (s (n + 1) - s 1) := by simp [s]
      rw [hs1]
      exact ⟨x 0, hxV 0, s (n + 1) - s 1, hsub le_rfl (Nat.succ_le_succ (Nat.zero_le n)), rfl⟩
  have h𝓤M : (𝓤 M).HasBasis (fun _ ↦ True) fun i ↦ (fun p : M × M ↦ p.1 - p.2) ⁻¹' V i :=
    uniformity_eq_comap_nhds_zero_swapped M ▸ hV.toHasBasis.comap _
  have hcauchy : CauchySeq s :=
    h𝓤M.cauchySeq_iff'.mpr fun i _ ↦
      ⟨i + 1, fun n hn ↦ hsub (Nat.succ_pos i) hn⟩
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x₀, mem_closure_of_tendsto hx₀ (Eventually.of_forall hmem0), ?_⟩
  have hpart : Tendsto (fun n ↦ (f : M → N) (s (n + 1))) atTop (𝓝 ((f : M → N) x₀)) :=
    (hf'.tendsto _).comp (hx₀.comp (tendsto_add_atTop_nat 1))
  refine tendsto_nhds_unique hpart ?_
  have hres : Tendsto (fun n ↦ y - (f : M → N) (s (n + 1))) atTop (𝓝 (0 : N)) := by
    refine (hasBasis_nhds_closure (0 : N)).tendsto_right_iff.mpr fun U hU ↦ ?_
    have hpre : (f : M → N) ⁻¹' U ∈ 𝓝 (0 : M) := hf (by rw [map_zero]; exact hU)
    obtain ⟨n₀, -, hn₀⟩ := hV.toHasBasis.mem_iff.mp hpre
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact closure_mono ((Set.image_mono ((hV.antitone (hn.trans (Nat.le_succ n))).trans hn₀)).trans
      (Set.image_preimage_subset _ _)) (hxres n)
  simpa [s] using hres.neg.add_const y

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
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr fun S hS ↦ ?_
  rw [Filter.mem_map] at hS
  obtain ⟨S₀, hS₀, hS₀cl⟩ := (hasBasis_nhds_closure (0 : M)).mem_iff.mp hS
  obtain ⟨V, hV, hVadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero M
  obtain ⟨n₀, -, hn₀⟩ := hV.toHasBasis.mem_iff.mp hS₀
  have hW : (𝓝 (0 : M)).HasAntitoneBasis fun n ↦ V (n₀ + 1 + n) :=
    hV.comp_mono (fun _ _ hab ↦ Nat.add_le_add_left hab _)
      ((tendsto_add_atTop_nat (n₀ + 1)).congr fun n ↦ Nat.add_comm n (n₀ + 1))
  have hWadd : ∀ n, V (n₀ + 1 + (n + 1)) + V (n₀ + 1 + (n + 1)) ⊆ V (n₀ + 1 + n) :=
    fun n ↦ hVadd (n₀ + 1 + n)
  have hnhds : ∀ n, closure ((f : M → N) '' V (n₀ + 1 + n)) ∈ 𝓝 (0 : N) :=
    fun n ↦ h _ (hW.toHasBasis.mem_of_mem (i := n) trivial)
  refine Filter.mem_of_superset (hnhds 0) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image_closure_add_of_mem_closure_image f hfc hW hWadd
    (fun n ↦ hnhds (n + 1)) hy
  exact hS₀cl (closure_mono ((hVadd n₀).trans hn₀) hx)

end TauCeti

end
