/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OpenMapping.Basic
public import TauCeti.Topology.Algebra.OpenMapping.Sequence
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# Open mapping theorem for complete uniform additive groups

`TauCeti/Topology/Algebra/OpenMapping/Henkel.lean` proves Henkel's open mapping theorem for
complete first-countable *nonarchimedean* groups, where a countable basis of open subgroups at
zero makes every null sequence summable. For general complete first-countable uniform additive
groups (in particular Fréchet spaces over `ℝ` or `ℂ`), an open subgroup basis is replaced by an
antitone basis `V : ℕ → Set M` of closed symmetric neighbourhoods of zero satisfying
`V (n + 1) + V (n + 1) ⊆ V n`.

If `x n ∈ V (n + 1)`, the partial sums `∑ i ∈ Finset.range n, x i` are Cauchy for the uniform
structure (`TauCeti.mem_image_of_mem_closure_image_of_add_subset`), hence converge by completeness
to a limit in `V 0`. This removes the closure from `closure (f '' U) ∈ 𝓝 0` and yields the open
mapping theorem (`TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_complete`) and quotient theorem
(`TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_complete`) for surjective continuous equivariant
homomorphisms out of complete first-countable uniform additive groups over rings with a zero
sequence of units.

## Main results

* `TauCeti.exists_antitone_basis_closed_symmetric_add_subset`: every neighbourhood of zero in a
  first-countable topological additive group contains `V 0` for an antitone basis `V` of closed
  symmetric neighbourhoods of zero with `V (n + 1) + V (n + 1) ⊆ V n`.
* `TauCeti.mem_image_of_mem_closure_image_of_add_subset`: `closure (f '' V 1) ⊆ f '' V 0` along
  such a basis when the source is complete and each `closure (f '' V (n + 1))` is a neighbourhood
  of zero.
* `TauCeti.isOpenMap_of_closure_image_mem_nhds_of_complete`: an additive map continuous at zero out
  of a complete first-countable uniform additive group is open once `closure (f '' U)` is a
  neighbourhood of zero for every neighbourhood `U` of zero.
* `TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_complete` and
  `TauCeti.HasZeroSequenceOfUnits.isQuotientMap_of_complete`: the open mapping and quotient
  theorems for surjective equivariant additive maps from a complete first-countable uniform
  additive group to a `T₀` Baire topological additive group over a ring with a zero sequence of
  units.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter I, §3, Theorem 1 (Banach–Schauder open mapping
  theorem for Fréchet spaces).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.11.
-/

public section

open Filter Topology
open scoped Pointwise Uniformity

namespace TauCeti

section ClosureRemoval

variable {M N : Type*} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N]

/-- **Removing the closure.** Let `V` be an antitone basis of neighbourhoods of zero in a complete
uniform additive group `M` with `V 0` closed, each `V n` symmetric, and
`V (n + 1) + V (n + 1) ⊆ V n`.
If `f : M → N` is an additive homomorphism continuous at zero such that each
`closure (f '' V (n + 1))` is a neighbourhood of zero in `N`, then
`closure (f '' V 1) ⊆ f '' V 0`. -/
theorem mem_image_of_mem_closure_image_of_add_subset {F : Type*} [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (hf : ContinuousAt (f : M → N) 0) {V : ℕ → Set M}
    (hV : (𝓝 (0 : M)).HasAntitoneBasis V) (hV0 : IsClosed (V 0)) (hVsym : ∀ n, -V n = V n)
    (hadd : ∀ n, V (n + 1) + V (n + 1) ⊆ V n)
    (hVN : ∀ n, closure ((f : M → N) '' V (n + 1)) ∈ 𝓝 (0 : N))
    {y : N} (hy : y ∈ closure ((f : M → N) '' V 1)) :
    y ∈ (f : M → N) '' V 0 := by
  have hf' : Continuous (f : M → N) := continuous_of_continuousAt_zero f hf
  obtain ⟨x, hxV, hxres⟩ :=
    exists_seq_mem_and_sub_sum_mem f (fun n ↦ V (n + 1)) (fun n ↦ hVN (n + 1)) hy
  let s : ℕ → M := fun n ↦ ∑ i ∈ Finset.range n, x i
  have hIco {m k : ℕ} (hmk : m ≤ k) : s k - s m ∈ V m := by
    refine Nat.decreasingInduction' (fun j _ _ hj ↦ ?_) hmk ?_
    · have hsplit : s k - s j = x j + (s k - s (j + 1)) := by
        simp [s, Finset.sum_range_succ, sub_add_eq_sub_sub]
      rw [hsplit]
      exact hadd j (Set.add_mem_add (hxV j) hj)
    · rw [sub_self]
      exact mem_of_mem_nhds (hV.mem k)
  -- The partial sums form a Cauchy sequence because `s k - s m ∈ V m` for `m ≤ k`.
  have hcauchy : CauchySeq s := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero M, tendsto_comap_iff]
    refine hV.toHasBasis.tendsto_right_iff.2 fun n _ ↦ ?_
    filter_upwards [eventually_ge_atTop (n, n)] with p hp
    rcases le_total p.1 p.2 with h12 | h21
    · exact hV.antitone hp.1 (hIco h12)
    · have hmem : -(s p.1 - s p.2) ∈ -V p.2 := Set.neg_mem_neg.2 (hIco h21)
      rw [neg_sub, hVsym p.2] at hmem
      exact hV.antitone hp.2 hmem
  obtain ⟨x₀, hx₀⟩ := CompleteSpace.complete hcauchy
  refine ⟨x₀, hV0.mem_of_tendsto hx₀ (Eventually.of_forall fun n ↦ ?_), ?_⟩
  · simpa [s] using hIco (Nat.zero_le n)
  · have hpart : Tendsto (fun n ↦ (f : M → N) (s (n + 1))) atTop (𝓝 ((f : M → N) x₀)) :=
      ((hf'.tendsto x₀).comp hx₀).comp (tendsto_add_atTop_nat 1)
    -- Residuals `y - f (s (n + 1))` lie in `closure (f '' V (n + 2))`, hence tend to zero.
    have hres : Tendsto (fun n ↦ y - (f : M → N) (s (n + 1))) atTop (𝓝 (0 : N)) := by
      refine (hasBasis_nhds_closure (0 : N)).tendsto_right_iff.2 fun U hU ↦ ?_
      obtain ⟨n₀, hn₀⟩ := hV.mem_iff.1 (hf (by simpa using hU))
      filter_upwards [eventually_ge_atTop n₀] with n hn
      exact closure_mono ((Set.image_mono ((hV.antitone (by omega)).trans hn₀)).trans
        (Set.image_preimage_subset _ _)) (hxres n)
    exact tendsto_nhds_unique hpart (by simpa using hres.neg.add_const y)

/-- **Openness from the closure step.** An additive map continuous at zero out of a complete
first-countable uniform additive group into a `T₀` topological additive group is open once
`closure (f '' U)` is a neighbourhood of zero for every neighbourhood `U` of zero. -/
theorem isOpenMap_of_closure_image_mem_nhds_of_complete [(𝓝 (0 : M)).IsCountablyGenerated]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    (hfc : ContinuousAt (f : M → N) 0)
    (h : ∀ U ∈ 𝓝 (0 : M), closure ((f : M → N) '' U) ∈ 𝓝 (0 : N)) :
    IsOpenMap (f : M → N) := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.2 fun S hS ↦ ?_
  rw [Filter.mem_map] at hS
  obtain ⟨V, hV, hV0, hVc, hVsym, hadd⟩ := exists_antitone_basis_closed_symmetric_add_subset hS
  refine Filter.mem_of_superset (h (V 1) (hV.mem 1)) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image_of_mem_closure_image_of_add_subset f hfc hV (hVc 0) hVsym hadd
    (fun n ↦ h (V (n + 1)) (hV.mem (n + 1))) hy
  exact hV0 hx

end ClosureRemoval

section OpenMapping

variable {A M N : Type*} [MonoidWithZero A] [TopologicalSpace A] [HasZeroSequenceOfUnits A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [(𝓝 (0 : M)).IsCountablyGenerated] [MulActionWithZero A M]
  [AddGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N]
  [MulAction A N] [ContinuousConstSMul A N]

/-- **Open mapping theorem for complete first-countable uniform additive groups.** A surjective
continuous `A`-equivariant additive map from a complete first-countable uniform additive group to
a `T₀` Baire topological additive group is open, when `A` has a zero sequence of units.

Only continuity at zero is asked of `f`, and only continuity in the scalar at zero is asked of
the action on `M`. -/
theorem HasZeroSequenceOfUnits.isOpenMap_of_complete [BaireSpace N] {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsOpenMap (f : M → N) :=
  isOpenMap_of_closure_image_mem_nhds_of_complete f hfc fun _ hU ↦
    HasZeroSequenceOfUnits.closure_image_mem_nhds_zero f hf hc hU

/-- **Quotient form of the complete uniform-group open mapping theorem.** Under the hypotheses of
`TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_complete`, `f` is a quotient map. -/
theorem HasZeroSequenceOfUnits.isQuotientMap_of_complete [BaireSpace N] {F : Type*} [FunLike F M N]
    [MulActionHomClass F A M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Surjective f)
    (hfc : ContinuousAt (f : M → N) 0) (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) :
    IsQuotientMap (f : M → N) :=
  (HasZeroSequenceOfUnits.isOpenMap_of_complete f hf hfc hc).isQuotientMap
    (continuous_of_continuousAt_zero f hfc) hf

end OpenMapping

end TauCeti
