/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Proper actions of cocompact subgroups

Let a topological group `G` act continuously on a space `X`, and let `N` be a subgroup of `G` with
`G ⧸ N` compact. This file shows that if `N` acts properly on `X`, then so does `G`
(`ProperSMul.of_compactSpace_quotient`), when `G` is weakly locally compact.

As `G` is weakly locally compact, `G = C N` for a compact set `C`. The map
`(c, n, x) ↦ (c n • x, x)` from `C × N × X` to `X × X` is proper: it is the product of `C` with the
proper map `(n, x) ↦ (n • x, x)`, followed by the homeomorphism `(c, y, x) ↦ (c, c • y, x)` and the
projection along the compact space `C`. It factors through the surjection `(c, n, x) ↦ (c n, x)`
onto `G × X`, so `(g, x) ↦ (g • x, x)` is proper as well.

The converse, that a closed subgroup of a group acting properly acts properly, holds without
compactness and is in Mathlib (`properSMul_of_isClosedEmbedding`).

The motivating example is an extension `G` of a compact torus by a group `K` acting properly, as in
the presentations of toric orbifolds as orbit spaces of `K`.

## Main results

* `ProperSMul.of_compactSpace_quotient`: if a cocompact subgroup acts properly, so does the group.
* `ProperSMul.of_finiteIndex`: if a finite-index subgroup acts properly, so does the group.

## References

* N. Bourbaki, *General Topology*, Chapter III, §4 (proper actions).
-/

public section

open Set

/-- **Properness from a cocompact subgroup.** If a subgroup `N` of a weakly locally compact
topological group `G` is cocompact and acts properly on `X`, then a continuous action of `G` on `X`
extending that of `N` is proper. -/
theorem ProperSMul.of_compactSpace_quotient {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (N : Subgroup G) [CompactSpace (G ⧸ N)] [ProperSMul N X] :
    ProperSMul G X := by
  obtain ⟨C, hC, hCN⟩ :=
    (QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ (Γ := N)).1 inferInstance
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have h₁ : IsProperMap fun p : C × (N × X) ↦ (p.1, (p.2.1 • p.2.2, p.2.2)) :=
    isProperMap_id.prodMap (ProperSMul.isProperMap_smul_pair (G := N) (X := X))
  let e : C × (X × X) ≃ₜ C × (X × X) :=
    { toFun p := (p.1, ((p.1 : G) • p.2.1, p.2.2))
      invFun p := (p.1, ((p.1 : G)⁻¹ • p.2.1, p.2.2))
      left_inv p := by simp
      right_inv p := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₂ : IsProperMap (Prod.snd : C × (X × X) → X × X) := isProperMap_snd_of_compactSpace
  refine ⟨isProperMap_of_comp_of_surj (f := fun p : C × (N × X) ↦ ((p.1 : G) * p.2.1, p.2.2))
    (by fun_prop) (by fun_prop) ?_ fun ⟨g, x⟩ ↦ ?_⟩
  · convert h₂.comp (e.isProperMap.comp h₁) using 1
    ext p <;> simp [e, mul_smul, Subgroup.smul_def]
  · obtain ⟨c, hc, n, hn, rfl⟩ := hCN.ge (mem_univ g)
    exact ⟨(⟨c, hc⟩, (⟨n, hn⟩, x)), rfl⟩

/-- **Properness from a finite-index subgroup.** If a finite-index subgroup `N` of a weakly locally
compact topological group `G` acts properly on `X`, then a continuous action of `G` on `X`
extending that of `N` is proper. The quotient `G ⧸ N` is finite, hence compact, so this is the
finite-index case of `ProperSMul.of_compactSpace_quotient`. -/
theorem ProperSMul.of_finiteIndex {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (N : Subgroup G) [N.FiniteIndex] [ProperSMul N X] : ProperSMul G X := by
  exact ProperSMul.of_compactSpace_quotient N
