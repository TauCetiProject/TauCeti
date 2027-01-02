/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.Sphere.Moore.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.FreeLoop
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback.SquareMap
import TauCeti.Topology.MappingSpace.Sphere.Moore.Replacement

/-!
# The constant free Moore loops and the double loop space

Let `X` be a space, `x` a point of `X`, `𝓛X` its space of free Moore loops
(`TauCeti.MooreFreeLoopSpace`), `⋆` the constant loop at `x` and `i : X → 𝓛X` the inclusion of the
constant loops (`TauCeti.MooreFreeLoopSpace.constMap`). The homotopy pullback of `⋆` and `i`, in
its Moore-path model, consists of the pairs of a point `y` of `X` and a Moore path in `𝓛X` from `⋆`
to the constant loop at `y`. This file compares it with the space `P_{⋆→X} 𝓛₀X` of Moore paths from
`⋆` to a constant loop in the space `𝓛₀X` of contractible loops parametrized by the circle
(`TauCeti.BasedConstContractibleMoorePaths`), which is homotopy equivalent to the double loop space
`Ω²X` (`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`). The comparison reads a path of
Moore loops as a path of maps from the circle, and is a weak homotopy equivalence.

The free Moore loops are the ones on which closed broken geodesics live, with varying durations.
The comparison transports to them the identification of the homotopy pullback with `Ω²X` which
Barraud, Damian, Humilière and Oancea use in the proof of their Proposition 5.11.

## Main definitions

* `TauCeti.MooreFreeLoopSpace.constMapPullbackToBasedPaths`: the comparison map.

## Main results

* `TauCeti.MooreFreeLoopSpace.map_subtypeVal_constMapPullbackToBasedPaths`: it applies the
  comparison of free Moore loops with maps from the circle to every point of the Moore path.
* `TauCeti.MooreFreeLoopSpace.isWeakHomotopyEquivalence_constMapPullbackToBasedPaths`: it is a weak
  homotopy equivalence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
-/

public section

noncomputable section

open ContinuousMap
open scoped Topology Topology.Homotopy

namespace TauCeti.MooreFreeLoopSpace

variable (X : Type*) [TopologicalSpace X] (x : X)

/-- The homotopy pullback of the constant loop at `x` and the constant loops does not change if `𝓛X`
is replaced by the contractible loops `𝓛₀X`. -/
private def contractiblePullbackHomeomorph :
    MooreReplacementPullback (.const Unit (constContractible x)) (constContractibleMap X) ≃ₜ
      MooreReplacementPullback (.const Unit (const x)) (constMap X) :=
  MooreReplacementPullback.subtypeValHomeomorph
    (fun _ hγ _ hδ ↦ mem_contractibleLoops_of_joined hγ hδ)
    (ContinuousMap.ext fun _ ↦ coe_constContractible x)
    (ContinuousMap.ext fun y ↦ by simp)

/-- The map induced on homotopy pullbacks by the comparison of contractible free Moore loops with
contractible circle loops. -/
private def contractiblePullbackToCircleMap :
    C(MooreReplacementPullback (.const Unit (constContractible x)) (constContractibleMap X),
      MooreReplacementPullback (.const Unit (constContractibleLoop x)) constContractibleLoop) :=
  MooreReplacementPullback.squareMap (.id Unit) toCircleMapContractible (.id X)
    (ContinuousMap.ext fun _ ↦ (toCircleMapContractible_constContractible x).symm)
    (ContinuousMap.ext fun y ↦ by simp)

/-- **From the homotopy pullback of the constant loops to paths of circle loops.** A point `y` of
`X` with a Moore path in the free Moore loop space from the constant loop at `x` to the constant
loop at `y` is sent to this path, with its points read as contractible loops parametrized by the
circle (`map_subtypeVal_constMapPullbackToBasedPaths`). -/
def constMapPullbackToBasedPaths :
    C(MooreReplacementPullback (.const Unit (const x)) (constMap X),
      BasedConstContractibleMoorePaths X x) :=
  ((constContractibleLoopPullbackHomeomorph X x).toContinuousMap.comp
    (contractiblePullbackToCircleMap X x)).comp
      (contractiblePullbackHomeomorph X x).symm.toContinuousMap

/-- The comparison `constMapPullbackToBasedPaths` applies `TauCeti.MooreFreeLoopSpace.toCircleMap`
to every point of the Moore path. This determines it, since `𝓛₀X` is a subspace of `C(S¹, X)`. -/
@[simp]
theorem map_subtypeVal_constMapPullbackToBasedPaths
    (y : MooreReplacementPullback (.const Unit (const x)) (constMap X)) :
    (constMapPullbackToBasedPaths X x y : MoorePath (TauCeti.contractibleLoops X)).map
        (subtypeVal _) = y.snd.path.map toCircleMap := by
  have h : ((contractiblePullbackHomeomorph X x).symm y).snd.path.map (subtypeVal _) =
      y.snd.path :=
    MooreReplacementPullback.map_path_snd_subtypeValHomeomorph_symm _ _ _ y
  have h' (z) : ((contractiblePullbackToCircleMap X x) z).val.2.path =
      z.snd.path.map toCircleMapContractible :=
    (congrArg MooreReplacement.path (MooreReplacementPullback.snd_squareMap ..)).trans
      (MooreReplacement.path_squareMap ..)
  rw [← h, constMapPullbackToBasedPaths, comp_apply, comp_apply, Homeomorph.coe_toContinuousMap,
    coe_constContractibleLoopPullbackHomeomorph_apply, h', MoorePath.map_map, MoorePath.map_map]
  exact congrArg (MoorePath.map · _) (ContinuousMap.ext coe_toCircleMapContractible)

/-- **The homotopy pullback of the constant free Moore loops and one of them** is weakly homotopy
equivalent to the space of Moore paths of contractible circle loops from this loop to a constant
loop, and so to the double loop space
(`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`). -/
theorem isWeakHomotopyEquivalence_constMapPullbackToBasedPaths :
    (constMapPullbackToBasedPaths X x).IsWeakHomotopyEquivalence := by
  have h : (toCircleMapContractible (X := X)).IsWeakHomotopyEquivalence := by
    convert (homotopyEquivContractibleLoops X).isWeakHomotopyEquivalence
    exact ContinuousMap.ext fun γ ↦ (homotopyEquivContractibleLoops_apply γ).symm
  exact ((constContractibleLoopPullbackHomeomorph X x).isWeakHomotopyEquivalence.comp
    (MooreReplacementPullback.isWeakHomotopyEquivalence_squareMap .id h .id _ _)).comp
      (contractiblePullbackHomeomorph X x).symm.isWeakHomotopyEquivalence

end TauCeti.MooreFreeLoopSpace
