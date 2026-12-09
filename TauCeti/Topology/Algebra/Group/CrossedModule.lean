/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.CrossedModule.Equivariant

/-!
# The continuous boundary of a crossed module

For a crossed module `∂ : T → H` whose source `T` is discrete, the boundary is continuous for any
topology on `H`. This file bundles it as a continuous homomorphism `T →ₜ* H`, together with its
equivariance for a compatible action of a topological group `G`, in the form taken by the maps
induced on continuous nonabelian cohomology (`TauCeti.NonabelianH1.map`). A map `p : H → Q` that
is exact after the bundled boundary kills the boundary (`Function.MulExact.apply_boundary_eq_one`),
which is the form in which the projection of a short exact sequence `1 → T → H → Q → 1` is used.
It is shared by the continuous cohomology of crossed modules in each degree.

## Main definitions

* `TauCeti.CrossedModule.continuousBoundary`: the boundary of a crossed module with discrete
  source, as a continuous homomorphism.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {G T H : Type*} [Group T] [TopologicalSpace T] [DiscreteTopology T] [Group H]
  [TopologicalSpace H] (M : CrossedModule T H)

/-- The boundary of a crossed module with discrete source, as a continuous homomorphism. -/
def continuousBoundary : T →ₜ* H :=
  { M.boundary with continuous_toFun := continuous_of_discreteTopology }

@[simp]
theorem continuousBoundary_apply (t : T) : M.continuousBoundary t = M.boundary t :=
  (rfl)

/-- A map out of `H` whose kernel is the image of the boundary kills the boundary. -/
theorem _root_.Function.MulExact.apply_boundary_eq_one {Q : Type*} [One Q] {p : H → Q}
    (h : Function.MulExact M.continuousBoundary p) (t : T) : p (M.boundary t) = 1 :=
  h.apply_apply_eq_one t

/-- The equivariance of the boundary, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, M.continuousBoundary)` taken by `TauCeti.NonabelianH1.map`. -/
theorem continuousBoundary_smul [Group G] [TopologicalSpace G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] [M.IsEquivariant G] (g : G) (t : T) :
    M.continuousBoundary (ContinuousMonoidHom.id G g • t) = g • M.continuousBoundary t :=
  IsEquivariant.boundary_smul g t

end CrossedModule

end TauCeti
