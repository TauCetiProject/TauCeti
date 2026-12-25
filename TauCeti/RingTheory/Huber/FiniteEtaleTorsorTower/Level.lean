/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Tower.Basic
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.Topology.Algebra.Module.Finite

/-!
# The levels of a finite étale torsor tower as Huber pairs

Let `(A, A⁺)` be a Huber pair and `T` a finite étale torsor tower over the ring `A`
(`TauCeti.FiniteEtaleTorsorTower`), with levels `A_i` and finite groups `G i`. The tower is purely
algebraic. This file gives each level `A_i`, a finite projective `A`-module, its natural
`A`-module topology, and makes the tower a directed system of Huber pairs `(A_i, A_i⁺)`, where
`A_i⁺` is the integral closure of the image of `A⁺`.

Each `A_i` is a Huber ring, a Tate ring if `A` is, and Hausdorff if `A` is. The transition maps
and the elements of `G i` act as morphisms of Huber pairs, because every `A`-algebra map between
finite `A`-algebras is one.

The topology on `A_i` is a global instance: it is attached to the projection
`TauCeti.FiniteEtaleTorsorTower.level`, whose value carries no other topology.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.levelPair`: the Huber pair `(A_i, A_i⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.levelStructureHom`: the structure morphism
  `(A, A⁺) → (A_i, A_i⁺)`.
* `TauCeti.FiniteEtaleTorsorTower.transitionHom`: the transition maps, as morphisms
  `(A_i, A_i⁺) → (A_j, A_j⁺)`.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.continuous_transition`: the transition maps are continuous.
* `TauCeti.FiniteEtaleTorsorTower.transitionHom_comp_transitionHom`: the transition morphisms
  compose.
* The instances `ContinuousConstSMul (T.G i) (T.level i)` and
  `IsInvariantSubring (T.G i) (T.levelPair P i).plus`: the group `G i` acts on `(A_i, A_i⁺)` by
  automorphisms of Huber pairs.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, Lemma 15.3 and Proposition 15.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, Lemma 10.1.6.
-/

public section

universe u

open Topology

namespace TauCeti.FiniteEtaleTorsorTower

open Huber

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j k : T.ι}

section Topology

variable [TopologicalSpace A]

/-- The levels of a finite étale torsor tower over a topological ring carry the natural topology
of a finite module over the base. -/
instance topologicalSpaceLevel (i : T.ι) : TopologicalSpace (T.level i) :=
  moduleTopology A (T.level i)

/-- The topology on a level is the module topology over the base. -/
instance isModuleTopology_level (i : T.ι) : IsModuleTopology A (T.level i) := ⟨rfl⟩

/-- The levels of a finite étale torsor tower over a topological ring are topological rings. -/
instance isTopologicalRing_level [IsTopologicalRing A] (i : T.ι) :
    IsTopologicalRing (T.level i) :=
  IsModuleTopology.isTopologicalRing A (T.level i)

/-- The levels of a finite étale torsor tower over a Hausdorff ring are Hausdorff. -/
instance t2Space_level [IsTopologicalRing A] [T2Space A] (i : T.ι) : T2Space (T.level i) :=
  have : Module.FinitePresentation A (T.level i) := .of_finite_of_finitePresentation A _
  have : Module.Projective A (T.level i) := Module.Flat.projective_of_finitePresentation
  t2Space_moduleTopology_of_projective

/-- The transition maps of a finite étale torsor tower are continuous. -/
@[fun_prop]
theorem continuous_transition [IsTopologicalRing A] (h : i ≤ j) : Continuous (T.transition h) :=
  IsModuleTopology.continuous_of_linearMap (T.transition h).toLinearMap

/-- The finite group at level `i` acts on that level by continuous maps. -/
instance continuousConstSMul_level [IsTopologicalRing A] (i : T.ι) :
    ContinuousConstSMul (T.G i) (T.level i) :=
  ⟨fun g ↦ IsModuleTopology.continuous_of_linearMap
    (DistribSMul.toLinearMap A (T.level i) g)⟩

end Topology

section Pair

variable [TopologicalSpace A] [IsTopologicalRing A]

/-- The levels of a finite étale torsor tower over a Huber ring are Huber rings. -/
instance isHuberRing_level [IsHuberRing A] (i : T.ι) : IsHuberRing (T.level i) :=
  .of_isModuleTopology (A := A)

/-- The levels of a finite étale torsor tower over a Tate ring are Tate rings. -/
instance isTateRing_level [IsTateRing A] (i : T.ι) : IsTateRing (T.level i) :=
  .of_isModuleTopology (A := A)

variable [IsHuberRing A] (P : Pair A)

/-- **The Huber pair of a level.** For a Huber pair `(A, A⁺)`, the level `A_i` with its natural
topology and the integral closure `A_i⁺` of the image of `A⁺`. -/
noncomputable def levelPair (i : T.ι) : Pair (T.level i) :=
  P.finiteAlgebra (T.level i)

/-- The Huber pair of a level is the Huber pair of the finite `A`-algebra `A_i`. -/
theorem levelPair_def (i : T.ι) : T.levelPair P i = P.finiteAlgebra (T.level i) :=
  (rfl)

/-- The plus ring `A_i⁺` is the integral closure of the image of `A⁺`. -/
@[simp]
theorem levelPair_plus (i : T.ι) :
    (T.levelPair P i).plus =
      (integralClosure (P.plus.map (algebraMap A (T.level i))) (T.level i)).toSubring :=
  Pair.finiteAlgebra_plus P (T.level i)

/-- An element of `A_i` lies in `A_i⁺` if and only if it is integral over the image of `A⁺`. -/
theorem mem_levelPair_plus {a : T.level i} :
    a ∈ (T.levelPair P i).plus ↔ IsIntegral (P.plus.map (algebraMap A (T.level i))) a :=
  Pair.mem_finiteAlgebra_plus P (T.level i)

/-- The structure morphism `(A, A⁺) → (A_i, A_i⁺)` of a level. -/
noncomputable def levelStructureHom (i : T.ι) : Pair.Hom P (T.levelPair P i) :=
  Pair.finiteAlgebra.algebraHom P (T.level i)

/-- The underlying map of the structure morphism of a level is `algebraMap A A_i`. -/
@[simp]
theorem levelStructureHom_toRingHom (i : T.ι) :
    (T.levelStructureHom P i).toRingHom = algebraMap A (T.level i) :=
  Pair.finiteAlgebra.algebraHom_toRingHom P (T.level i)

/-- The structure morphism of the Huber pair of a level is finite étale. -/
theorem isFiniteEtale_levelStructureHom (i : T.ι) : (T.levelStructureHom P i).IsFiniteEtale :=
  Pair.finiteAlgebra.isFiniteEtale_algebraHom P (T.level i)

/-- The transition maps of a finite étale torsor tower, as morphisms of Huber pairs
`(A_i, A_i⁺) → (A_j, A_j⁺)`. -/
noncomputable def transitionHom (h : i ≤ j) : Pair.Hom (T.levelPair P i) (T.levelPair P j) :=
  Pair.finiteAlgebra.lift (T.levelStructureHom P j) (T.levelStructureHom_toRingHom P j)
    (T.transition h)

/-- The underlying map of the transition morphism is the transition map. -/
@[simp]
theorem transitionHom_toRingHom (h : i ≤ j) :
    (T.transitionHom P h).toRingHom = (T.transition h).toRingHom :=
  Pair.finiteAlgebra.lift_toRingHom ..

/-- The transition morphism along `i ≤ i` is the identity. -/
@[simp]
theorem transitionHom_self (h : i ≤ i) : T.transitionHom P h = Pair.Hom.id (T.levelPair P i) :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

/-- The transition morphisms compose. -/
@[simp]
theorem transitionHom_comp_transitionHom (hij : i ≤ j) (hjk : j ≤ k) :
    (T.transitionHom P hjk).comp (T.transitionHom P hij) = T.transitionHom P (hij.trans hjk) :=
  Pair.Hom.ext <| RingHom.ext fun a ↦ by simp

/-- The transition morphisms are morphisms under `(A, A⁺)`. -/
@[simp]
theorem transitionHom_comp_levelStructureHom (h : i ≤ j) :
    (T.transitionHom P h).comp (T.levelStructureHom P i) = T.levelStructureHom P j :=
  Pair.finiteAlgebra.lift_comp_algebraHom ..

/-- The finite group `G i` preserves the plus ring `A_i⁺`. As it acts by continuous maps, it acts
on `(A_i, A_i⁺)` by automorphisms of Huber pairs. -/
instance isInvariantSubring_levelPair_plus (i : T.ι) :
    IsInvariantSubring (T.G i) (T.levelPair P i).plus where
  smul_mem g a ha := by
    simpa using (Pair.finiteAlgebra.lift (T.levelStructureHom P i)
      (T.levelStructureHom_toRingHom P i)
      (MulSemiringAction.toAlgHom A (T.level i) g)).map_mem_plus a ha

end Pair

end TauCeti.FiniteEtaleTorsorTower
