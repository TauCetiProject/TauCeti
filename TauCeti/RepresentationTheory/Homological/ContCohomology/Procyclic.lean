/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# First cohomology of topologically cyclic groups

A continuous cocycle on a topologically cyclic group with `T₁` coefficients is determined by
its value on a generator. If `g - 1` acts surjectively, this value is the value of a coboundary,
so `H¹` vanishes. Surjectivity, rather than bijectivity, is useful for divisible torsion
coefficients, like `ℚ_p/ℤ_p` with a nontrivial scalar action. For finite cyclic groups, see
`TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic`.

For a split projection of coefficients, if the generator minus the identity maps onto the
kernel of the projection, first cohomology of the coefficients and of the retained summand agree.
This adapts the dense-generator vanishing argument in
`TauCeti.ContCohomology.subsingleton_H1_of_dense_zpowers_of_surjective`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  (1.7.7) (cohomology of procyclic groups).
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- A cocycle is a coboundary when it agrees with a coboundary at a dense cyclic generator. -/
theorem H1_mk_eq_zero_of_dense_zpowers {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G)) (c : Z1 G M) (m : M)
    (hm : g • m - m = c.val g) : (c : H1 G M) = 0 := by
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  have heq : d0 G M m = c.val :=
    eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top (s := {g})
      (B1_le_Z1 G M (d0_mem_B1 m)) c.property
      (by rwa [← Subgroup.zpowers_eq_closure, ← Subgroup.dense_iff_topologicalClosure_eq_top])
      (fun a ha ↦ (Set.mem_singleton_iff.mp ha).symm ▸ (d0_apply m g).trans hm)
  exact ⟨m, fun a ↦ (d0_apply m a).symm.trans (congrFun heq a)⟩

/-- If `g` topologically generates `G` and `g - 1` acts surjectively on the coefficients,
then the first continuous cohomology of `G` vanishes. -/
theorem subsingleton_H1_of_dense_zpowers_of_surjective {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (hs : Function.Surjective fun m : M ↦ g • m - m) : Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨m, hm⟩ := hs (c.val g)
    exact H1_mk_eq_zero_of_dense_zpowers hg c m hm

section Split

variable {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N]

private theorem explicitCoeff1_injective_of_splitProjection {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) :
    Function.Injective (explicitCoeff1 G M f hf) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.mem_ker, explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨n, hn⟩ := hx
    have hfn : g • n - n = f (c.val g) :=
      (hn g).trans (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G) f hf
        (fun a x ↦ f.map_smul a x) c g)
    have hfsmul : f (g • s n) = g • f (s n) := f.map_smul g (s n)
    let z := c.val g - (g • s n - s n)
    have hz : f z = 0 := by
      dsimp only [z]
      rw [map_sub, map_sub, hfsmul, hfs, ← hfn, sub_self]
    obtain ⟨m, hm⟩ := hker z hz
    have hvalue : g • (s n + m) - (s n + m) = c.val g := by
      calc
        _ = (g • s n - s n) + (g • m - m) := by rw [smul_add]; abel
        _ = _ := by rw [hm]; dsimp only [z]; abel
    exact H1_mk_eq_zero_of_dense_zpowers hg c (s n + m) hvalue

omit [IsTopologicalGroup G] [T1Space M] in
private theorem explicitCoeff1_rightInverse_of_splitProjection
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n) :
    Function.RightInverse (explicitCoeff1 G N s hs) (explicitCoeff1 G M f hf) := by
  intro x
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  have he : f.comp s = DistribMulActionHom.id G := by ext n; exact hfs n
  have hc : explicitCoeff1 G N (f.comp s) (hf.comp hs) = AddMonoidHom.id _ :=
    (explicitCoeff1_congr G N (f.comp s) (DistribMulActionHom.id G)
      (hf.comp hs) continuous_id he).trans (explicitCoeff1_id G N)
  rw [hc]
  rfl

/-- A split coefficient projection induces an isomorphism on first continuous cohomology
when the generator minus the identity maps onto the kernel of the projection. -/
noncomputable def H1.equivOfSplitProjectionOfDenseZpowers {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) : H1 G M ≃+ H1 G N :=
  AddEquiv.ofBijective (explicitCoeff1 G M f hf)
    ⟨explicitCoeff1_injective_of_splitProjection hg f s hf hfs hker,
      (explicitCoeff1_rightInverse_of_splitProjection f s hf hs hfs).surjective⟩

/-- This equivalence acts by the coefficient projection. -/
@[simp]
theorem H1.equivOfSplitProjectionOfDenseZpowers_apply {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) (c : H1 G M) :
    H1.equivOfSplitProjectionOfDenseZpowers hg f s hf hs hfs hker c =
      explicitCoeff1 G M f hf c := by
  rfl

/-- The inverse equivalence acts by the coefficient section. -/
@[simp]
theorem H1.equivOfSplitProjectionOfDenseZpowers_symm_apply {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (f : M →+[G] N) (s : N →+[G] M) (hf : Continuous f) (hs : Continuous s)
    (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, g • m - m = x) (c : H1 G N) :
    (H1.equivOfSplitProjectionOfDenseZpowers hg f s hf hs hfs hker).symm c =
      explicitCoeff1 G N s hs c := by
  apply (H1.equivOfSplitProjectionOfDenseZpowers hg f s hf hs hfs hker).injective
  rw [AddEquiv.apply_symm_apply, H1.equivOfSplitProjectionOfDenseZpowers_apply]
  exact (explicitCoeff1_rightInverse_of_splitProjection f s hf hs hfs c).symm

end Split

end TauCeti.ContCohomology
