/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.InverseTopology

import TauCeti.Topology.LocallyClosed

/-!
# Thomason subsets and weakly visible points

Thomason subsets are unions of closed sets with quasi-compact complement. They are precisely
the open subsets of the inverse topology (`TauCeti.isOpen_inverseTopology_iff_sUnion`). A point is
visible when its closure in the original topology is Thomason, and weakly visible when its singleton
is a difference of two Thomason subsets, equivalently locally closed in the inverse topology
(`TauCeti.isLocallyClosed_iff_exists_sdiff`).

In a Noetherian space all specialization-closed subsets are Thomason, so every point is visible.
In a T0 prespectral space each visible point is weakly visible, so in particular every point of a
Noetherian T0 space is weakly visible. The inverse topology of a T1 prespectral space is T1,
giving another class of spaces with every point weakly visible.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), 1161-1185, Definitions 5.7 and 7.9, Proposition 7.13.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Camb. J. Math. 11 (2023), Definition 2.3.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- In a Noetherian space the Thomason subsets are exactly the specialization-closed subsets. -/
theorem isOpen_inverseTopology_iff_stableUnderSpecialization [NoetherianSpace X] {s : Set X} :
    IsOpen[inverseTopology X] s ↔ StableUnderSpecialization s := by
  refine ⟨stableUnderSpecialization_of_isOpen_inverseTopology, fun h ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := stableUnderSpecialization_iff_exists_sUnion_eq.mp h
  exact isOpen_inverseTopology_iff_sUnion.mpr
    ⟨S, fun t ht ↦ ⟨hS t ht, NoetherianSpace.isCompact _⟩, hEq.symm⟩

/-- A visible point of a T0 prespectral space is weakly visible. The singleton is the intersection
of its original closure with its inverse closure, since specialization is antisymmetric. -/
theorem isLocallyClosed_singleton_inverseTopology_of_isOpen_closure [PrespectralSpace X]
    [T0Space X] (x : X) (hx : IsOpen[inverseTopology X] (closure ({x} : Set X))) :
    @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  refine (@isLocallyClosed_iff_exists_sdiff X (inverseTopology X) {x}).mpr
    ⟨closure {x}, (@closure X (inverseTopology X) {x})ᶜ, hx,
      @IsClosed.isOpen_compl X (inverseTopology X) _ (@isClosed_closure X (inverseTopology X) _),
      ?_⟩
  rw [Set.sdiff_eq, compl_compl]
  ext y
  constructor
  · intro hy
    exact ⟨subset_closure hy, @subset_closure X (inverseTopology X) _ _ hy⟩
  · intro hy
    exact mem_singleton_iff.mpr ((specializes_inverseTopology_iff.mp
      ((@specializes_iff_mem_closure X (inverseTopology X) x y).mpr hy.2)).antisymm
        (specializes_iff_mem_closure.mpr hy.1)).eq

/-- Every point of a Noetherian space is visible: its closure is Thomason, because the complement
of the closure is quasi-compact. -/
theorem isOpen_closure_singleton_inverseTopology_of_noetherian [NoetherianSpace X] (x : X) :
    IsOpen[inverseTopology X] (closure ({x} : Set X)) :=
  isOpen_inverseTopology_of_isClosed isClosed_closure (NoetherianSpace.isCompact _)

/-- Every point of a Noetherian T0 space is weakly visible, since it is visible. -/
theorem isLocallyClosed_singleton_inverseTopology_of_noetherian [NoetherianSpace X] [T0Space X]
    (x : X) : @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  exact isLocallyClosed_singleton_inverseTopology_of_isOpen_closure x
    (isOpen_closure_singleton_inverseTopology_of_noetherian x)

/-- Every point of a T1 prespectral space is weakly visible. -/
theorem isLocallyClosed_singleton_inverseTopology_of_t1 [PrespectralSpace X] [T1Space X]
    (x : X) : @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  exact @IsClosed.isLocallyClosed X {x} (inverseTopology X)
    (@isClosed_singleton X (inverseTopology X) (t1Space_inverseTopology (X := X)) x)

end TauCeti
