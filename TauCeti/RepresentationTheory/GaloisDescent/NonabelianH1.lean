/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.LinearTwist

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RepresentationTheory.GaloisDescent.InvariantBasis

/-!
# Hilbert's Theorem 90 for general linear groups, in nonabelian cohomology

Let a group `G` act on a field `L`, and semilinearly on an `L`-vector space `V`. Then `G` acts on
the group `V ≃ₗ[L] V` of linear automorphisms by conjugation. If `G` is finite and acts faithfully
on `L`, then the nonabelian cohomology `H¹(G, V ≃ₗ[L] V)` is trivial: a cocycle twists the action
on `V`, and Galois descent gives invariant bases for both actions. The space `V` can have infinite
dimension.

The conjugation action is the scoped instance `LinearEquiv.conjMulDistribMulAction`. The twisted
space `TauCeti.NonabelianH1.Cocycle.Twist` is in
`TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.LinearTwist`.

## Main result

* `TauCeti.GaloisDescent.subsingleton_nonabelianH1_linearEquiv`: `H¹(G, V ≃ₗ[L] V)` is trivial.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

public section

open scoped LinearEquiv

namespace TauCeti.GaloisDescent

open NonabelianH1

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

/-- **Hilbert's Theorem 90 for general linear groups.** Let a finite group `G` act faithfully on
the field `L` and semilinearly on an `L`-vector space `V`. Then the nonabelian cohomology
`H¹(G, V ≃ₗ[L] V)` is trivial, for the action by conjugation and for all topologies. -/
instance subsingleton_nonabelianH1_linearEquiv [Finite G] [FaithfulSMul G L]
    [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[L] V)] :
    Subsingleton (NonabelianH1 G (V ≃ₗ[L] V)) := by
  suffices h : ∀ f : Cocycle G (V ≃ₗ[L] V), mk f = 1 from
    ⟨fun x y ↦ x.induction_on fun f ↦ y.induction_on fun f' ↦ by rw [h, h]⟩
  intro f
  obtain ⟨s, e, he⟩ := exists_linearEquiv_finsupp_forall_smul G L f.Twist
  obtain ⟨s₀, e₀, he₀⟩ := exists_linearEquiv_finsupp_forall_smul G L V
  let b := Module.Basis.ofRepr (f.toTwist ≪≫ₗ e)
  let b₀ := Module.Basis.ofRepr e₀
  let σ := b.indexEquiv b₀
  let a : V ≃ₗ[L] V := b.equiv b₀ σ
  -- In coordinates, `a` reads the `σ`-renamed coordinates of `f.toTwist w`.
  have ha (w : V) (j : s₀) : e₀ (a w) j = e (f.toTwist w) (σ.symm j) := by
    rw [← Finsupp.equivMapDomain_apply]
    exact DFunLike.congr_fun (b.repr_equiv_apply b₀ σ w) j
  refine mk_eq_one_iff.2 ⟨a, fun g ↦ LinearEquiv.ext fun v ↦ ?_⟩
  rw [mul_apply_eq_comp, LinearEquiv.conj_smul_apply, LinearEquiv.coe_inv,
    LinearEquiv.eq_symm_apply]
  refine e₀.injective (Finsupp.ext fun j ↦ ?_)
  have hj := he g (f.toTwist (g⁻¹ • v)) (σ.symm j)
  rw [Cocycle.smul_toTwist, smul_inv_smul] at hj
  rw [ha, he₀, ha, hj]

end TauCeti.GaloisDescent
