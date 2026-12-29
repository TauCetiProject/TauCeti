/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Separation and complete regularity of groups

A group with separately continuous multiplication is Hausdorff as soon as one point has a
Hausdorff neighborhood (`SeparatelyContinuousMul.t2Space_of_mem_nhds`). This applies to groups
charted over a Hausdorff model space, even without continuous inversion.

The right uniformity of a topological group induces its original topology. Uniformizability
therefore makes every topological group completely regular, and a T0 topological group is T35.
The additive counterparts use the corresponding right uniformity.

A group with a topology for which the translations and the inversion are continuous is an R₀ space
(`SeparatelyContinuousMul.r0Space`).

A topological group is also Hausdorff as soon as some map to a `T1` space, continuous at `1`,
separates `1` from the points near it
(`IsTopologicalGroup.t2Space_of_continuousAt_of_eventually_ne`), for instance a map with a left
inverse near `1` (`IsTopologicalGroup.t2Space_of_continuousAt_of_eventually_eq`). It is Hausdorff,
too, as soon as every element of the closure of `1` has a conjugate in a fixed totally disconnected
subset (`IsTopologicalGroup.t2Space_of_forall_mem_closure_exists_conj_mem`).

In a Hausdorff group, any finitely many distinct elements translate a suitable open neighbourhood
of `1` to pairwise disjoint sets
(`Function.Injective.exists_isOpen_one_mem_pairwise_disjoint_preimage_mul_right`).

## References

* Mathlib, `Topology/Algebra/IsUniformGroup/Defs.lean`, the right uniformity.
* Mathlib, `Topology/UniformSpace/Uniformizable.lean`, complete regularity of uniform spaces.
-/

public section

open Topology

/-- A group with separately continuous multiplication is Hausdorff if one point has a
Hausdorff neighborhood. Continuity of inversion is not required. -/
@[to_additive /-- An additive group with separately continuous addition is Hausdorff if one point
has a Hausdorff neighborhood. Continuity of negation is not required. -/]
theorem SeparatelyContinuousMul.t2Space_of_mem_nhds {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {U : Set G} [T2Space U] {c : G} (hU : U ∈ 𝓝 c) : T2Space G := by
  refine t2Space_iff_disjoint_nhds.mpr fun x y hxy ↦ ?_
  by_contra h
  -- A common point of these neighborhoods lets us translate both points into the interior of U.
  have hV (g : G) : {z | c * (g⁻¹ * z) ∈ interior U} ∈ 𝓝 g :=
    ((continuous_id.const_mul g⁻¹).const_mul c).continuousAt.preimage_mem_nhds
      (by simpa using interior_mem_nhds.mpr hU)
  obtain ⟨z, hx, hy⟩ := Set.not_disjoint_iff.mp
    (fun hd ↦ h (Filter.disjoint_of_disjoint_of_mem hd (hV x) (hV y)))
  -- This homeomorphism takes x and y to the two points of U found above, in reverse order.
  let e := (Homeomorph.mulRight (y⁻¹ * z)).trans (Homeomorph.mulLeft (c * x⁻¹))
  have h₁ : e x ∈ interior U := by simpa [e, ← mul_assoc] using hy
  have h₂ : e y ∈ interior U := by simpa [e, mul_assoc] using hx
  have hd : Disjoint (𝓝 (⟨e x, interior_subset h₁⟩ : U)) (𝓝 (⟨e y, interior_subset h₂⟩ : U)) :=
    disjoint_nhds_nhds.mpr fun he ↦ hxy (e.injective (congrArg Subtype.val he))
  rw [← Filter.disjoint_map Subtype.val_injective,
    map_nhds_subtypeVal, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h₁),
    map_nhds_subtypeVal, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h₂)] at hd
  exact h ((Filter.disjoint_map e.injective).mp (by rwa [e.map_nhds_eq, e.map_nhds_eq]))

/-- A group whose multiplication is separately continuous and whose inversion is continuous is an
R₀ space. -/
@[to_additive /-- An additive group whose addition is separately continuous and whose negation is
continuous is an R₀ space. -/]
theorem SeparatelyContinuousMul.r0Space {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G] : R0Space G where
  specializes_symm := ⟨fun x y h ↦ by
    -- The map `z ↦ x * z⁻¹ * y` exchanges `x` and `y`.
    simpa using h.map ((continuous_inv.const_mul x).mul_const y)⟩

namespace IsTopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A topological group is Hausdorff if some map `φ` to a `T1` space is continuous at `1` and takes
at points `x ≠ 1` near `1` a value other than `φ 1`. -/
@[to_additive /-- A topological additive group is Hausdorff if some map `φ` to a `T1` space is
continuous at `0` and takes at points `x ≠ 0` near `0` a value other than `φ 0`. -/]
theorem t2Space_of_continuousAt_of_eventually_ne {X : Type*} [TopologicalSpace X] [T1Space X]
    {φ : G → X} (hφ : ContinuousAt φ 1) (h : ∀ᶠ x in 𝓝 (1 : G), x ≠ 1 → φ x ≠ φ 1) :
    T2Space G := by
  refine t2Space_of_one_sep fun x hx ↦ ?_
  by_contra! H
  -- `x` lies in every neighbourhood of `1`, so `φ x` lies in every neighbourhood of `φ 1`
  refine H _ h hx (by_contra fun h0 ↦ ?_)
  exact H _ (hφ.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm h0)))
    (Set.mem_singleton _)

/-- A topological group is Hausdorff if some map `φ` to a `T1` space is continuous at `1` and has
a left inverse `ψ` near `1`. -/
@[to_additive /-- A topological additive group is Hausdorff if some map `φ` to a `T1` space is
continuous at `0` and has a left inverse `ψ` near `0`. -/]
theorem t2Space_of_continuousAt_of_eventually_eq {X : Type*} [TopologicalSpace X] [T1Space X]
    {φ : G → X} {ψ : X → G} (hφ : ContinuousAt φ 1) (h : ∀ᶠ x in 𝓝 (1 : G), ψ (φ x) = x) :
    T2Space G :=
  t2Space_of_continuousAt_of_eventually_ne hφ <|
    h.mono fun x hx hx1 he ↦ hx1 (by rw [← hx, he, h.self_of_nhds])

/-- A topological group is Hausdorff if every element of the closure of `1` has a conjugate in a
fixed totally disconnected subset. -/
@[to_additive /-- A topological additive group is Hausdorff if every element of the closure of `0`
has a conjugate in a fixed totally disconnected subset. -/]
theorem t2Space_of_forall_mem_closure_exists_conj_mem {J : Set G} (hJ : IsTotallyDisconnected J)
    (h : ∀ x ∈ closure ({1} : Set G), ∃ s : G, s * x * s⁻¹ ∈ J) : T2Space G := by
  have : T1Space G := IsTopologicalGroup.t1Space G <| isClosed_of_closure_subset fun x hx ↦ by
    obtain ⟨s, hs⟩ := h x hx
    obtain ⟨r, hr⟩ := h 1 (subset_closure rfl)
    have hc : s * x * s⁻¹ ∈ closure ({1} : Set G) := by
      rw [← Subgroup.coe_topologicalClosure_bot] at hx ⊢
      exact (Subgroup.is_normal_topologicalClosure ⊥).conj_mem _ hx s
    -- The closure of `1` is connected, and so is each set between `{1}` and it.
    have hpre : IsPreconnected ({1, s * x * s⁻¹} : Set G) :=
      isPreconnected_singleton.subset_closure (by simp)
        (Set.insert_subset (subset_closure rfl) (Set.singleton_subset_iff.mpr hc))
    have h1 : (1 : G) ∈ J := by simpa using hr
    have heq : s * x * s⁻¹ = 1 :=
      hJ _ (Set.insert_subset h1 (Set.singleton_subset_iff.mpr hs)) hpre (by simp) (by simp)
    exact conj_eq_one_iff.mp heq
  infer_instance

/-- A topological group is completely regular for its given topology. -/
@[to_additive /-- A topological additive group is completely regular for its given topology. -/]
instance completelyRegularSpace : CompletelyRegularSpace G :=
  .of_exists_uniformSpace ⟨IsTopologicalGroup.rightUniformSpace G, rfl⟩

/-- A T0 topological group is a T35 space. -/
@[to_additive /-- A T0 topological additive group is a T35 space. -/]
instance t35Space [T0Space G] : T35Space G := ⟨⟩

end IsTopologicalGroup

namespace Function.Injective

/-- **Disjoint translates of a neighbourhood of the identity.** In a Hausdorff group, finitely many
distinct elements `t i` have an open neighbourhood `U` of `1` whose translates
`{x | x * t i ∈ U}` are pairwise disjoint. Only separate continuity of the multiplication is
needed. -/
@[to_additive /-- **Disjoint translates of a neighbourhood of zero.** In a Hausdorff additive
group, finitely many distinct elements `t i` have an open neighbourhood `U` of `0` whose
translates `{x | x + t i ∈ U}` are pairwise disjoint. Only separate continuity of the addition is
needed. -/]
theorem exists_isOpen_one_mem_pairwise_disjoint_preimage_mul_right {G ι : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [T2Space G] [Finite ι] {t : ι → G}
    (ht : Function.Injective t) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      Pairwise (Function.onFun Disjoint fun i ↦ (· * t i) ⁻¹' U) := by
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range fun i ↦ (t i)⁻¹).t2_separation
  refine ⟨⋂ i, (· * (t i)⁻¹) ⁻¹' V (t i)⁻¹,
    isOpen_iInter_of_finite fun i ↦ (hV _).2.preimage (continuous_mul_const _),
    Set.mem_iInter.2 fun i ↦ by simpa using (hV (t i)⁻¹).1, fun i j hij ↦ ?_⟩
  refine (hdisj ⟨i, rfl⟩ ⟨j, rfl⟩ fun h ↦ hij (ht (inv_injective h))).mono ?_ ?_
  · exact fun x hx ↦ by simpa using Set.mem_iInter.1 hx i
  · exact fun x hx ↦ by simpa using Set.mem_iInter.1 hx j

end Function.Injective
