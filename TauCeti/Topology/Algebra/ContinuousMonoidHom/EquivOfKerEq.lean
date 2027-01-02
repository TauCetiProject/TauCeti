/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Targets of strict homomorphisms with the same kernel

Two surjective strict homomorphisms `f : G →* H` and `f' : G →* H'` of topological groups with the
same kernel identify `H` and `H'` as topological groups, by the isomorphism sending `f x` to
`f' x`: by the topological first isomorphism theorem
(`ContinuousMulEquiv.quotientKerEquivOfSurjective`) both targets are the quotient of `G` by the
common kernel. This is the topological counterpart of `LinearMap.equivOfSurjectiveOfKerEq`.

## Main definitions

* `ContinuousMulEquiv.ofSurjectiveOfKerEq` and `ContinuousAddEquiv.ofSurjectiveOfKerEq`: the
  isomorphism `H ≃ₜ* H'`, with the evaluation lemmas `ofSurjectiveOfKerEq_apply` and
  `ofSurjectiveOfKerEq_symm_apply`.
-/

public section

namespace ContinuousMulEquiv

open Topology

variable {G H H' : Type*} [Group G] [Group H] [Group H'] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace H'] (f : G →* H) (f' : G →* H')

/-- Two surjective strict homomorphisms `f : G →* H` and `f' : G →* H'` with the same kernel
identify their targets as topological groups. -/
@[to_additive /-- Two surjective strict homomorphisms `f : G →+ H` and `f' : G →+ H'` with the same
kernel identify their targets as topological additive groups. -/]
noncomputable def ofSurjectiveOfKerEq (hf : IsStrictMap f) (hs : Function.Surjective f)
    (hf' : IsStrictMap f') (hs' : Function.Surjective f') (hk : f.ker = f'.ker) : H ≃ₜ* H' :=
  (quotientKerEquivOfSurjective f hf hs).symm.trans
    ((Subgroup.quotientContinuousMulEquivOfEq hk).trans (quotientKerEquivOfSurjective f' hf' hs'))

/-- The isomorphism `ofSurjectiveOfKerEq` sends `f x` to `f' x`. -/
@[to_additive (attr := simp) /-- The isomorphism `ofSurjectiveOfKerEq` sends `f x` to
`f' x`. -/]
theorem ofSurjectiveOfKerEq_apply (hf : IsStrictMap f) (hs : Function.Surjective f)
    (hf' : IsStrictMap f') (hs' : Function.Surjective f') (hk : f.ker = f'.ker) (x : G) :
    ofSurjectiveOfKerEq f f' hf hs hf' hs' hk (f x) = f' x := by
  rw [ofSurjectiveOfKerEq, trans_apply, trans_apply, quotientKerEquivOfSurjective_symm_apply,
    Subgroup.quotientContinuousMulEquivOfEq_mk, quotientKerEquivOfSurjective_apply_mk]

/-- The inverse of the isomorphism `ofSurjectiveOfKerEq` sends `f' x` to `f x`. -/
@[to_additive (attr := simp) /-- The inverse of the isomorphism `ofSurjectiveOfKerEq` sends `f' x`
to `f x`. -/]
theorem ofSurjectiveOfKerEq_symm_apply (hf : IsStrictMap f) (hs : Function.Surjective f)
    (hf' : IsStrictMap f') (hs' : Function.Surjective f') (hk : f.ker = f'.ker) (x : G) :
    (ofSurjectiveOfKerEq f f' hf hs hf' hs' hk).symm (f' x) = f x :=
  (symm_apply_eq _).2 (ofSurjectiveOfKerEq_apply f f' hf hs hf' hs' hk x).symm

end ContinuousMulEquiv
