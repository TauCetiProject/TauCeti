/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic

/-!
# Cyclically trivial first cohomology

`H1Cyc G M` is the subgroup of `H¹(G, M)` of the classes that vanish on every cyclic subgroup of
`G`. It measures the failure of the cyclic subgroups to detect first cohomology. The usual setting
is a finite group `G` and a `G`-module `M`; the results here need neither finiteness of `G` nor
discreteness of `M`.

A class lies in `H1Cyc G M` exactly when a representing cocycle `b` satisfies
`b σ ∈ (σ - 1) M` for every `σ : G`. The subgroups are preserved by pullback along compatible
pairs, hence by restriction and by equivariant coefficient maps. They vanish when some subgroup
`N` acting trivially on `M` generates `G` together with one element, in particular for cyclic `G`,
for a trivial action, and for an action that factors through a cyclic quotient.

## Main definitions

* `TauCeti.ContCohomology.H1Cyc`: the cyclically trivial classes of `H¹(G, M)`.

## Main results

* `TauCeti.ContCohomology.H1pi_mem_H1Cyc_iff`: the pointwise criterion on cocycles.
* `ContinuousMonoidHom.explicitMap1_mem_H1Cyc`: compatible pairs preserve `H1Cyc`.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_leftInverse`: the vanishing passes to direct summands.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_sup_zpowers_eq_top`: the vanishing criterion.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*,
  arXiv:1904.06512v2, Definition 4.3.
* B. Poonen, E. Rains, *Random maximal isotropic subspaces and Selmer groups*, J. Amer. Math. Soc.
  **25** (2012), 245–269, Proposition 3.3: the source for the vanishing for permutation modules and
  their direct summands.
-/

public section

namespace TauCeti.ContCohomology

universe uG uH uM uN

variable (G : Type uG) [Group G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The cyclically trivial first cohomology `H¹_cyc(G, M)`: the classes of `H¹(G, M)` whose
restriction to every cyclic subgroup of `G` vanishes. -/
def H1Cyc : AddSubgroup (H1 G M) :=
  ⨅ (S : Subgroup G) (_ : IsCyclic S), (explicitRes1 G M S).ker

/-- `H1Cyc G M` is the intersection of the kernels of restriction to the cyclic subgroups. -/
theorem H1Cyc_def :
    H1Cyc G M = ⨅ (S : Subgroup G) (_ : IsCyclic S), (explicitRes1 G M S).ker := (rfl)

variable {G M}

/-- A class is cyclically trivial exactly when it restricts to zero on every cyclic subgroup. -/
@[simp]
theorem mem_H1Cyc_iff {x : H1 G M} :
    x ∈ H1Cyc G M ↔ ∀ S : Subgroup G, IsCyclic S → explicitRes1 G M S x = 0 := by
  simp only [H1Cyc, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- The class of a continuous `1`-cocycle `b` is cyclically trivial exactly when
`b σ ∈ (σ - 1) M` for every `σ`. The condition therefore does not depend on the representative. -/
@[simp high]
theorem H1pi_mem_H1Cyc_iff (b : Z1 G M) :
    (b : H1 G M) ∈ H1Cyc G M ↔ ∀ σ : G, ∃ m : M, σ • m - m = (b : G → M) σ := by
  rw [mem_H1Cyc_iff]
  refine ⟨fun h σ ↦ ?_, fun h S _ ↦ ?_⟩
  · have h0 := h (Subgroup.zpowers σ) inferInstance
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
    obtain ⟨m, hm⟩ := h0
    refine ⟨m, ?_⟩
    simpa [cocyclesMap1_apply, Subgroup.smul_def] using hm ⟨σ, Subgroup.mem_zpowers σ⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
    rw [explicitRes1_mk, H1pi_eq_zero_iff_exists_smul_sub_eq g hg]
    obtain ⟨m, hm⟩ := h g
    exact ⟨m, by simpa [cocyclesMap1_apply, Subgroup.smul_def] using hm⟩

/-- Pullback along a compatible pair carries cyclically trivial classes to cyclically trivial
classes. -/
theorem _root_.ContinuousMonoidHom.explicitMap1_mem_H1Cyc
    {H : Type uH} [Group H] [TopologicalSpace H]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) {x : H1 G M} (hx : x ∈ H1Cyc G M) :
    explicitMap1 G M H N φ f hf hequiv x ∈ H1Cyc H N := by
  rw [mem_H1Cyc_iff] at hx ⊢
  intro T _
  have : IsCyclic (T.map (φ : H →* G)) :=
    isCyclic_of_surjective _ ((φ : H →* G).subgroupMap_surjective T)
  exact φ.explicitRes1_explicitMap1_eq_zero_of_map_le f hf hequiv le_rfl (hx _ this)

/-- Restriction to a subgroup carries cyclically trivial classes to cyclically trivial classes. -/
theorem _root_.Subgroup.explicitRes1_mem_H1Cyc (S : Subgroup G) {x : H1 G M} (hx : x ∈ H1Cyc G M) :
    explicitRes1 G M S x ∈ H1Cyc S M := by
  rw [explicitRes1_eq_explicitMap1]
  exact ContinuousMonoidHom.explicitMap1_mem_H1Cyc _ _ _ _ hx

/-- An equivariant continuous coefficient map carries cyclically trivial classes to cyclically
trivial classes. -/
theorem _root_.DistribMulActionHom.explicitCoeff1_mem_H1Cyc
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (hf : Continuous f) {x : H1 G M} (hx : x ∈ H1Cyc G M) :
    explicitCoeff1 G M f hf x ∈ H1Cyc G N := by
  rw [explicitCoeff1_eq_explicitMap1]
  exact ContinuousMonoidHom.explicitMap1_mem_H1Cyc _ _ _ _ hx

/-- If `H1Cyc G N` vanishes, so does `H1Cyc G M` for each topological direct summand `M` of `N`,
that is, for each `M` with a continuous equivariant map `i : M → N` that has a continuous
equivariant left inverse `r`. -/
theorem H1Cyc_eq_bot_of_leftInverse
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (i : M →+[G] N) (r : N →+[G] M) (hi : Continuous i) (hr : Continuous r)
    (h : Function.LeftInverse r i) (hN : H1Cyc G N = ⊥) : H1Cyc G M = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  have hx' : explicitCoeff1 G M i hi x = 0 :=
    (AddSubgroup.eq_bot_iff_forall _).1 hN _ (i.explicitCoeff1_mem_H1Cyc hi hx)
  have hid : r.comp i = DistribMulActionHom.id G := DistribMulActionHom.ext h
  have hcomp := DFunLike.congr_fun (explicitCoeff1_comp G M i r hi hr) x
  rw [AddMonoidHom.comp_apply, hx', map_zero] at hcomp
  simpa [hid, explicitCoeff1_id] using hcomp

variable (G M)

/-- Cyclically trivial first cohomology vanishes if a subgroup `N` acting trivially on `M`
generates `G` together with one element `g`. The subgroup `N` need not be normal. -/
theorem H1Cyc_eq_bot_of_sup_zpowers_eq_top {N : Subgroup G} (hN : ∀ n ∈ N, ∀ m : M, n • m = m)
    {g : G} (hg : N ⊔ Subgroup.zpowers g = ⊤) : H1Cyc G M = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    rw [H1pi_mem_H1Cyc_iff] at hx
    obtain ⟨m, hm⟩ := hx g
    -- The cocycle `b - d⁰ m` vanishes at `g` and on `N`, hence everywhere.
    have hc : (b : G → M) - d0 G M m ∈ Z1 G M :=
      sub_mem b.property (B1_le_Z1 G M (d0_mem_B1 m))
    have htop : groupCohomology.zeroLocus (mem_Z1_iff.mp hc).2 = ⊤ := by
      rw [eq_top_iff, ← hg, sup_le_iff, Subgroup.zpowers_le]
      refine ⟨fun n hn ↦ ?_, ?_⟩
      · obtain ⟨m', hm'⟩ := hx n
        rw [hN n hn, sub_self] at hm'
        simp [← hm', hN n hn]
      · simp [← hm]
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨m, fun σ ↦ ?_⟩
    have hσ : σ ∈ groupCohomology.zeroLocus (mem_Z1_iff.mp hc).2 := htop ▸ Subgroup.mem_top σ
    rw [groupCohomology.mem_zeroLocus, Pi.sub_apply, d0_apply, sub_eq_zero] at hσ
    exact hσ.symm

/-- Cyclically trivial first cohomology vanishes if the action factors through a cyclic quotient
`G ⧸ N`. -/
theorem H1Cyc_eq_bot_of_isCyclic_quotient (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (hN : ∀ n ∈ N, ∀ m : M, n • m = m) : H1Cyc G M = ⊥ := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic (G ⧸ N)›
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine H1Cyc_eq_bot_of_sup_zpowers_eq_top G M hN (g := g) ?_
  rw [← QuotientGroup.map_mk'_eq_top, MonoidHom.map_zpowers, QuotientGroup.mk'_apply, hq]

/-- Cyclically trivial first cohomology of a cyclic group vanishes. -/
@[simp]
theorem H1Cyc_eq_bot_of_isCyclic [IsCyclic G] : H1Cyc G M = ⊥ := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic G›
  refine H1Cyc_eq_bot_of_sup_zpowers_eq_top G M (N := ⊥) (fun n hn m ↦ ?_) (g := g) ?_
  · rw [Subgroup.mem_bot.mp hn, one_smul]
  · rw [bot_sup_eq, hg]

/-- Cyclically trivial first cohomology vanishes for a trivial action. -/
theorem H1Cyc_eq_bot_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m) : H1Cyc G M = ⊥ :=
  H1Cyc_eq_bot_of_sup_zpowers_eq_top G M (N := ⊤) (fun n _ m ↦ htriv n m) (g := 1) (top_sup_eq _)

end TauCeti.ContCohomology
