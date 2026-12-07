/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Continuous linear maps into a space with an initial topology

Let `F` be a topological vector space whose topology is the coarsest one making a family of
continuous linear maps `L i : F →L[𝕜] G i` continuous, that is, `y ↦ (L i y)ᵢ` is inducing. This is
how spaces defined by local readings are topologized, for instance Hörmander's spaces of
distributions with prescribed wave front set on a manifold, read in charts. This file shows that
the topology of uniform convergence on bounded sets of `E →L[𝕜] F` is then also the initial one
for the post-compositions with the `L i`: a family `Φ : X → E →L[𝕜] F` is continuous exactly when
each `x ↦ L i ∘L Φ x` is continuous into `E →L[𝕜] G i`
(`ContinuousLinearMap.continuous_iff_forall_continuous_comp`).

This is the form in which hypocontinuity of a bilinear operation with values in such a space, the
continuity of one partial map into the space of continuous linear maps, is read off the
hypocontinuity of its local versions.

## Main results

* `ContinuousLinearMap.isInducing_postcomp_pi`: post-composition with a jointly inducing family is
  inducing for the topologies of uniform convergence on bounded sets.
* `ContinuousLinearMap.continuous_iff_forall_continuous_comp`: continuity into `E →L[𝕜] F` is
  continuity of the post-compositions with the family.
-/

public section

open Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NormedField 𝕜] {E F X : Type*} {ι : Type*} {G : ι → Type*}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [∀ i, AddCommGroup (G i)] [∀ i, Module 𝕜 (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalAddGroup (G i)] [∀ i, ContinuousConstSMul 𝕜 (G i)]
  [TopologicalSpace X]

/-- **Post-composition with a jointly inducing family is inducing.** If the topology of `F` is the
initial topology of a family of continuous linear maps `L i : F →L[𝕜] G i`, then the topology of
uniform convergence on bounded sets of `E →L[𝕜] F` is the initial topology of the
post-compositions `f ↦ L i ∘L f` into `E →L[𝕜] G i`. -/
theorem isInducing_postcomp_pi {L : ∀ i, F →L[𝕜] G i} (hL : IsInducing fun y i ↦ L i y) :
    IsInducing fun (f : E →L[𝕜] F) i ↦ (L i).comp f :=
  (piEquivL 𝕜 E G).symm.toHomeomorph.isInducing.comp
    (isInducing_postcomp (ContinuousLinearMap.pi L) hL)

/-- **Continuity into continuous linear maps with values in a space with an initial topology.** If
the topology of `F` is the initial topology of a family of continuous linear maps
`L i : F →L[𝕜] G i`, then a family `Φ : X → E →L[𝕜] F` is continuous for the topology of uniform
convergence on bounded sets exactly when each `x ↦ L i ∘L Φ x` is continuous into
`E →L[𝕜] G i`. -/
theorem continuous_iff_forall_continuous_comp {L : ∀ i, F →L[𝕜] G i}
    (hL : IsInducing fun y i ↦ L i y) {Φ : X → E →L[𝕜] F} :
    Continuous Φ ↔ ∀ i, Continuous fun x ↦ (L i).comp (Φ x) :=
  (isInducing_postcomp_pi hL).continuous_iff.trans continuous_pi_iff

end ContinuousLinearMap
