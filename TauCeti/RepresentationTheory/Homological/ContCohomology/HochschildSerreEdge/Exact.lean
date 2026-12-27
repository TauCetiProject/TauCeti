/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# The kernel of the Hochschild–Serre edge map

Let `N` be a compact normal subgroup of a topological group `G` and `M` a discrete `G`-module. If
the quotient map `G → G ⧸ N` has a continuous section, then the sequence

```text
H²(G ⧸ N, M ^ N) → ker (H²(G, M) → H²(N, M)) → H¹(G ⧸ N, H¹(N, M))
```

of inflation and the edge map `TauCeti.ContCohomology.hochschildSerreEdge` is exact. A continuous
section exists when `G` is profinite and `N` is closed. No vanishing of `H¹(N, M)` is assumed.

For the proof, let `c` be a `2`-cocycle on `G` whose class has edge zero. The primitive `b` of its
restriction can be chosen so that every cochain `edgeCochain c b g` is the coboundary of an element
`F g` of `M`, continuous in `g`. The section gives an extension `a` of `b` to `G` such that
`c - d¹ a` vanishes on `G × N`
(`TauCeti.ContCohomology.exists_continuous_extension_d1_eqOn_of_section`). For a
representative `g` of a coset the function `n ↦ (c - d¹ a) (n, g)` on `N` is then the coboundary of
`F g - a g`, so the class of `c - d¹ a` is inflated
(`TauCeti.ContCohomology.mk_mem_range_explicitInfl2_of_section`).

## Main statements

* `TauCeti.ContCohomology.hochschildSerreEdge_eq_zero_iff_of_section`: a class in the kernel of
  restriction has edge zero exactly when it is inflated, given a continuous section.
* `TauCeti.ContCohomology.hochschildSerreEdge_eq_zero_iff`: the same for `G` profinite.

## References

* G. Hochschild and J-P. Serre, *Cohomology of group extensions*, Trans. AMS 74 (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. II, §4.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply)

universe uG uM

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

namespace IsRestrictionPrimitive

variable {c : Z2 G M} {b : N → M}

/-- If the edge class of `c` vanishes, the primitive of its restriction can be chosen so that every
`edgeCochain c b g` is the coboundary of an element depending continuously on `g`. -/
private theorem exists_edgeCochain_eq_d0 [CompactSpace N] [DiscreteTopology M]
    (hb : IsRestrictionPrimitive (c : G × G → M) b)
    (h : (hb.cocycle : H1 (G ⧸ N) (DiscreteH1 N M)) = 0) :
    ∃ b' : N → M, IsRestrictionPrimitive (c : G × G → M) b' ∧
      ∃ F : G → M, Continuous F ∧ ∀ g, edgeCochain (c : G × G → M) b' g = d0 N M (F g) := by
  obtain ⟨z, hz⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 h)
  obtain ⟨ζ, hζ⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M z)
  have hζ0 : IsRestrictionPrimitive (0 : G × G → M) (ζ : N → M) :=
    ⟨(mem_Z1_iff.1 ζ.property).1, fun n n' => by
      rw [d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ζ.property).2, Pi.zero_apply,
        Pi.zero_apply]⟩
  have hb' : IsRestrictionPrimitive (c : G × G → M) (b - (ζ : N → M)) := by simpa using hb.sub hζ0
  -- subtracting `ζ` changes the class at `g` by `g • [ζ] - [ζ]`, so every class becomes zero
  have hB (g : G) : edgeCochain (c : G × G → M) (b - (ζ : N → M)) g ∈ B1 N M := by
    have h₁ : (hb.edgeZ1 g : H1 N M) = g • (ζ : H1 N M) - ζ := by
      rw [hζ, ← quotientMk_smul_H1, ← discreteH1Equiv_quotient_smul, ← map_sub, hz,
        hb.cocycle_apply_mk, AddEquiv.apply_symm_apply]
    rwa [mk_eq_smul_sub_iff, hb.coe_edgeZ1, ← edgeCochain_sub, sub_zero] at h₁
  obtain ⟨F, hF, hFc⟩ := exists_continuous_d0_eq (G := N) (M := M)
    (continuous_edgeCochain (N := N) (mem_Z2_iff.1 c.property).1 hb'.continuous) hB
  exact ⟨_, hb', F, hF, fun g => (hFc g).symm⟩

end IsRestrictionPrimitive

/-- **Exactness at `ker (H²(G, M) → H²(N, M))`**, given a continuous section of `G → G ⧸ N`: a class
that restricts to zero on `N` has edge zero exactly when it is inflated from `G ⧸ N`. For discrete
`G` every section is continuous. -/
theorem hochschildSerreEdge_eq_zero_iff_of_section [CompactSpace N] [DiscreteTopology M]
    {s : G ⧸ N → G} (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q)
    (x : (explicitRes2 G M N).ker) :
    hochschildSerreEdge G M N x = 0 ↔ (x : H2 G M) ∈ (explicitInfl2 G M N).range := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨c, b₀, hc, hb₀⟩ := exists_isRestrictionPrimitive x
    obtain ⟨b, hb, F, hF, hFc⟩ := hb₀.exists_edgeCochain_eq_d0
      ((hochschildSerreEdge_eq_mk_cocycle x hc hb₀).symm.trans hx)
    obtain ⟨a, ha, hab, hac⟩ := exists_continuous_extension_d1_eqOn_of_section hs hs_cont
      hs_cont.inv c hb.continuous hb.d1_eq
    obtain ⟨c', hc', hcc'⟩ := exists_coe_eq_sub_d1_and_mk_eq c ha
    rw [← hc, ← hcc']
    have hR (g : G) (n : N) : (c' : G × G → M) (g, n) = 0 := by
      rw [hc', Pi.sub_apply, hac, sub_self]
    refine mk_mem_range_explicitInfl2_of_section hs hR
      (x := fun q => F (s q) - a (s q)) ((hF.comp hs_cont).sub (ha.comp hs_cont)) fun q n => ?_
    -- `d⁰ (F g - a g)` is the edge cochain of `c' = c - d¹ a` and `0`
    have h := hR (s q) (inverseConjugationHom N (s q) n)
    rw [inverseConjugationHom_apply] at h
    rw [map_sub, ← hFc, ← edgeCochain_d1, funext hab, ← edgeCochain_sub, sub_self, ← hc',
      edgeCochain_apply, h, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_zero, zero_sub, neg_sub,
      sub_zero]
  · obtain ⟨x, hx⟩ := x
    rintro ⟨y, rfl⟩
    exact hochschildSerreEdge_explicitInfl2 G M N y

/-- **Exactness at `ker (H²(G, M) → H²(N, M))`** for a profinite group `G` and a compact,
equivalently closed, normal subgroup `N`: a class that restricts to zero on `N` has edge zero
exactly when it is inflated from `G ⧸ N`. -/
theorem hochschildSerreEdge_eq_zero_iff [CompactSpace G] [TotallyDisconnectedSpace G]
    [CompactSpace N] [DiscreteTopology M] (x : (explicitRes2 G M N).ker) :
    hochschildSerreEdge G M N x = 0 ↔ (x : H2 G M) ∈ (explicitInfl2 G M N).range := by
  obtain ⟨s, hs_cont, hs, -⟩ := exists_continuous_section N
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  exact hochschildSerreEdge_eq_zero_iff_of_section hs_cont hs x

end TauCeti.ContCohomology
