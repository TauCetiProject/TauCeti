/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Topology.Discrete

/-!
# When an inclusion of coefficients is bijective on first cohomology

Let `f : M → N` be an injective map of coefficient modules, equivariant along an isomorphism
`e : H ≃ G` of topological groups, with `N` discrete. This file gives a criterion on elements and
cocycles for the pullback `H¹(G, M) → H¹(H, N)` to be bijective.

## Main results

* `TauCeti.ContCohomology.explicitMap1_injective_of_forall_exists`: the pullback is injective if
  every `n : N` whose coboundary has values in `f(M)` differs from an `H`-invariant element by an
  element of `f(M)`.
* `TauCeti.ContCohomology.explicitMap1_surjective_of_forall_exists`: the pullback is surjective if
  every class of `H¹(H, N)` has a cocycle with values in `f(M)`.
-/

public section

namespace TauCeti.ContCohomology

variable {G H M N : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N] (e : H ≃ₜ* G) {f : M →+ N} (hf : Continuous f)
  (hequiv : ∀ (h : H) (m : M), f (e.toContinuousMonoidHom h • m) = h • f m)
  (hinj : Function.Injective f)

include hinj

/-- **Injectivity on first cohomology of an inclusion of coefficients.** Suppose that every `n : N`
with `h • n - n ∈ f(M)` for all `h : H` is the sum of an `H`-invariant element and an element of
`f(M)`. Then the pullback `H¹(G, M) → H¹(H, N)` is injective. -/
theorem explicitMap1_injective_of_forall_exists
    (hdesc : ∀ n : N, (∀ h : H, h • n - n ∈ f.range) → ∃ m : M, n - f m ∈ H0 H N) :
    Function.Injective (explicitMap1 G M H N e.toContinuousMonoidHom f hf hequiv) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
  obtain ⟨n, hn⟩ := hx
  have hn' (h : H) : h • n - n = f ((c : G → M) (e.toContinuousMonoidHom h)) :=
    (hn h).trans (cocyclesMap1_apply _ _ _ _ _ _ _ _ c h)
  obtain ⟨m, hm⟩ := hdesc n fun h ↦ ⟨_, (hn' h).symm⟩
  refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ⟨m, fun g ↦ hinj ?_⟩)
  obtain ⟨h, rfl⟩ := e.surjective g
  have hmh : h • n - h • f m = n - f m := by
    rw [← smul_sub]
    exact (FixedPoints.mem_addSubgroup _ _ _).1 hm h
  rw [map_sub]
  refine (congrArg (· - f m) (hequiv h m)).trans (Eq.trans ?_ (hn' h))
  rw [sub_eq_sub_iff_add_eq_add] at hmh ⊢
  rw [add_comm, ← hmh, add_comm]

/-- **Surjectivity on first cohomology of an inclusion of coefficients.** If `N` is discrete and
every class of `H¹(H, N)` is represented by a cocycle with values in `f(M)`, then the pullback
`H¹(G, M) → H¹(H, N)` is surjective. -/
theorem explicitMap1_surjective_of_forall_exists [DiscreteTopology N]
    (hrep : ∀ y : H1 H N, ∃ c : Z1 H N, (c : H1 H N) = y ∧ ∀ h, (c : H → N) h ∈ f.range) :
    Function.Surjective (explicitMap1 G M H N e.toContinuousMonoidHom f hf hequiv) := fun y ↦ by
  obtain ⟨c, rfl, hc⟩ := hrep y
  obtain ⟨hcont, hcocycle⟩ := mem_Z1_iff.1 c.property
  choose a ha using hc
  have hd : (fun g ↦ a (e.symm g)) ∈ Z1 G M := by
    refine mem_Z1_iff.2 ⟨continuous_of_injective_comp hinj ?_, fun g h ↦ hinj ?_⟩
    · simpa only [Function.comp_def, ha] using hcont.comp (map_continuous e.symm)
    · obtain ⟨g, rfl⟩ := e.surjective g
      obtain ⟨h, rfl⟩ := e.surjective h
      rw [map_add]
      refine Eq.trans ?_ (congrArg (· + f _) (hequiv g _)).symm
      simp only [← map_mul, ContinuousMulEquiv.symm_apply_apply, ha]
      exact hcocycle g h
  refine ⟨((⟨_, hd⟩ : Z1 G M) : H1 G M), ?_⟩
  rw [explicitMap1_mk]
  refine congrArg _ (Subtype.ext (funext fun h ↦ ?_))
  rw [cocyclesMap1_apply]
  exact (congrArg (fun h ↦ f (a h)) (e.symm_apply_apply h)).trans (ha h)

end TauCeti.ContCohomology
