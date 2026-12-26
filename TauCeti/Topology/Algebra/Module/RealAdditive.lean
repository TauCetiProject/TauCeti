/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Automatic continuity of additive maps between real topological vector spaces

A continuous additive map between real topological vector spaces is real linear (`map_real_smul`).
So the automatic continuity theorems for linear maps, whose hypothesis is the continuity of certain
composites of the map, hold for additive maps:

* the **closed graph theorem** in the form `LinearMap.continuous_of_injective_comp_eq`: an additive
  map `e : E → F` between real F-spaces is continuous as soon as `g ∘ e` is, for one injective
  continuous additive map `g` into a Hausdorff real topological vector space
  (`AddMonoidHom.continuous_of_injective_comp`);
* the **Banach–Steinhaus theorem** in the form `LinearMap.continuous_of_barrelledSpace`: an additive
  map from a barrelled space to continuous linear maps `F → G` is continuous for the topology of
  uniform convergence on bounded sets as soon as it is continuous pointwise
  (`AddMonoidHom.continuous_of_barrelledSpace`).

This saves checking homogeneity for maps, such as the passage from an operator to its action on a
space of distributions, whose compatibility with sums is known.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorems 2.6 and 2.15.
-/

public section

open Topology

namespace AddMonoidHom

/-- **Closed graph theorem for additive maps.** Let `e : E → F` be an additive map between real
F-spaces, and let `g` be an injective continuous additive map from `F` to a Hausdorff real
topological vector space. If `g ∘ e` is continuous, then so is `e`. -/
theorem continuous_of_injective_comp {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [(𝓝 (0 : E)).IsCountablyGenerated] [T0Space E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
    [(𝓝 (0 : F)).IsCountablyGenerated] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G] [T2Space G]
    (e : E →+ F) (g : F →+ G) (hg : Continuous g) (hg_inj : Function.Injective g)
    (h : Continuous fun x ↦ g (e x)) : Continuous e := by
  have : T2Space F := .of_injective_continuous hg_inj hg
  let e' : E →ₗ[ℝ] F :=
    { e with
      map_smul' := fun c x ↦ hg_inj <| by
        -- `g ∘ e` and `g` are continuous and additive, hence real linear.
        simpa [map_real_smul g hg] using map_real_smul (g.comp e) h c x }
  exact e'.continuous_of_injective_comp_eq h hg hg_inj fun _ ↦ rfl

/-- **Banach–Steinhaus theorem for additive families of operators.** Let `B` be an additive map from
a real barrelled space `E` to the continuous linear maps `F → G` into a Hausdorff locally convex
space. If `x ↦ B x y` is continuous for every `y`, then `B` is continuous for the topology of
uniform convergence on bounded sets. -/
theorem continuous_of_barrelledSpace {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [PolynormableSpace ℝ G] [T2Space G] (B : E →+ F →L[ℝ] G)
    (hB : ∀ y, Continuous fun x ↦ B x y) : Continuous B := by
  let B' : E →ₗ[ℝ] F →L[ℝ] G :=
    { B with
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun y ↦
        map_real_smul ((mk' (fun f : F →L[ℝ] G ↦ f y) fun _ _ ↦ rfl).comp B) (hB y) c x }
  exact B'.continuous_of_barrelledSpace hB

end AddMonoidHom
