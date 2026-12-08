/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.CrossedModule.Equivariant

/-!
# Continuous homomorphisms attached to crossed modules with discrete source

For a crossed module `∂ : T → H` whose source `T` is discrete, the boundary is continuous for any
topology on `H`. This file bundles it as a continuous homomorphism `T →ₜ* H`, together with its
equivariance for a compatible action of a topological group `G`, in the form taken by the maps
induced on continuous nonabelian cohomology (`TauCeti.NonabelianH1.map`). It is shared by the
continuous cohomology of crossed modules in each degree.

In the same way, the source component `f.left : T →* T'` of a morphism of crossed modules `f`
with discrete source is bundled as a continuous homomorphism `T →ₜ* T'`, together with its
equivariance along a continuous homomorphism `ψ : G' →ₜ* G`, for the maps induced on the
cohomology of crossed modules.

## Main definitions

* `TauCeti.CrossedModule.continuousBoundary`: the boundary of a crossed module with discrete
  source, as a continuous homomorphism.
* `TauCeti.CrossedModule.Hom.continuousLeft`: the homomorphism on the sources of a morphism of
  crossed modules with discrete source, as a continuous homomorphism, with its equivariance
  `TauCeti.CrossedModule.Hom.continuousLeft_smul`.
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

/-- The equivariance of the boundary, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, M.continuousBoundary)` taken by `TauCeti.NonabelianH1.map`. -/
theorem continuousBoundary_smul [Group G] [TopologicalSpace G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] [M.IsEquivariant G] (g : G) (t : T) :
    M.continuousBoundary (ContinuousMonoidHom.id G g • t) = g • M.continuousBoundary t :=
  IsEquivariant.boundary_smul g t

variable {T' H' : Type*} [Group T'] [TopologicalSpace T'] [Group H'] {M}
  {M' : CrossedModule T' H'}

omit [TopologicalSpace H] in
/-- The homomorphism on the sources of a morphism of crossed modules with discrete source, as a
continuous homomorphism. -/
def Hom.continuousLeft (f : M.Hom M') : T →ₜ* T' :=
  { f.left with continuous_toFun := continuous_of_discreteTopology }

omit [TopologicalSpace H] in
@[simp]
theorem Hom.continuousLeft_apply (f : M.Hom M') (t : T) : f.continuousLeft t = f.left t :=
  (rfl)

omit [TopologicalSpace H] in
/-- The equivariance of `f.left` along a continuous homomorphism `ψ : G' →ₜ* G`, stated for
`f.continuousLeft` in the form taken by `TauCeti.NonabelianH1.map`. -/
theorem Hom.continuousLeft_smul {G' : Type*} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] [MulDistribMulAction G T] [MulDistribMulAction G' T'] {ψ : G' →ₜ* G}
    (f : M.Hom M') (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t) (g : G') (t : T) :
    f.continuousLeft (ψ g • t) = g • f.continuousLeft t :=
  hl g t

end CrossedModule

end TauCeti
