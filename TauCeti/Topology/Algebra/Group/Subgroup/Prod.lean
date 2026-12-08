/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Constructions

/-!
# The product of two subgroups as a topological group

For subgroups `H` of `G` and `K` of `N`, Mathlib's `Subgroup.prodEquiv` identifies the product
subgroup `H.prod K` of `G × N` with `H × K` as groups. With the subspace topologies, the
identification is a homeomorphism, so `H.prod K ≃ₜ* H × K` as topological groups
(`Subgroup.prodContinuousMulEquiv`).

## Main definitions

* `Subgroup.prodContinuousMulEquiv H K`: `H.prod K ≃ₜ* H × K`, `g ↦ (g.1, g.2)`.
-/

public section

namespace Subgroup

variable {G N : Type*} [Group G] [Group N] [TopologicalSpace G] [TopologicalSpace N]

/-- The product of two subgroups is isomorphic to their product as topological groups:
`Subgroup.prodEquiv` with continuity in both directions. -/
@[to_additive /-- The product of two additive subgroups is isomorphic to their product as
topological additive groups: `AddSubgroup.prodEquiv` with continuity in both directions. -/]
def prodContinuousMulEquiv (H : Subgroup G) (K : Subgroup N) : H.prod K ≃ₜ* H × K where
  toMulEquiv := prodEquiv H K
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

variable {H : Subgroup G} {K : Subgroup N}

/-- The first component of `Subgroup.prodContinuousMulEquiv H K g` is `g.1`. -/
@[to_additive (attr := simp)
  /-- The first component of `AddSubgroup.prodContinuousAddEquiv H K g` is `g.1`. -/]
theorem coe_prodContinuousMulEquiv_apply_fst (g : H.prod K) :
    ((prodContinuousMulEquiv H K g).1 : G) = (g : G × N).1 :=
  (rfl)

/-- The second component of `Subgroup.prodContinuousMulEquiv H K g` is `g.2`. -/
@[to_additive (attr := simp)
  /-- The second component of `AddSubgroup.prodContinuousAddEquiv H K g` is `g.2`. -/]
theorem coe_prodContinuousMulEquiv_apply_snd (g : H.prod K) :
    ((prodContinuousMulEquiv H K g).2 : N) = (g : G × N).2 :=
  (rfl)

/-- `(Subgroup.prodContinuousMulEquiv H K).symm x` is the pair `(x.1, x.2)`. -/
@[to_additive (attr := simp)
  /-- `(AddSubgroup.prodContinuousAddEquiv H K).symm x` is the pair `(x.1, x.2)`. -/]
theorem coe_prodContinuousMulEquiv_symm_apply (x : H × K) :
    ((prodContinuousMulEquiv H K).symm x : G × N) = ((x.1 : G), (x.2 : N)) :=
  (rfl)

end Subgroup
