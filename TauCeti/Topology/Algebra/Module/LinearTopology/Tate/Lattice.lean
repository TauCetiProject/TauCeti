/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Lattices in topological modules

A *lattice* in a topological module `M` over a ring `R` is an open submodule `L` such that `L ⧸ U`
is finitely generated for every open submodule `U ≤ L`. For `M = R((t))` with `R` discrete the
submodules `t ^ n R⟦t⟧` are lattices. In a discrete module the lattices are the finitely generated
submodules, and in a linearly compact vector space they are the open subspaces.

Lattices are only interesting when there are enough of them; Tate modules are a class of
topological modules in which every neighbourhood of zero contains a lattice. This file contains the
part of the theory which does not need such a hypothesis. In every topological module two lattices
are commensurable, and lattices are preserved by open continuous linear maps and by products of two
modules. If addition is separately continuous, sums of two lattices and enlargements of a lattice by
a finitely generated quotient are lattices too.

The predicate is called `Submodule.IsTateLattice`, because `Submodule.IsLattice` is Mathlib's name
for a different notion without a topology: a finitely generated `R`-submodule of a module over an
`R`-algebra `A`, whose `R`-linearly independent subsets are `A`-linearly independent.

## Main definitions

* `Submodule.IsTateLattice`: the lattices of a topological module.

## Main results

* `Submodule.IsTateLattice.fg_map_mkQ`: the image of a lattice in `M ⧸ U` is finitely generated for
  every open submodule `U`. If `U` is a lattice too, this says that the two are commensurable.
* `Submodule.IsTateLattice.map`: an open continuous linear map sends lattices to lattices.
* `Submodule.IsTateLattice.prod`: products of lattices.
* `Submodule.IsTateLattice.sup`: sums of lattices, when addition is separately continuous.
* `Submodule.IsTateLattice.sup_of_fg`: sums of a lattice and a finitely generated submodule.
* `Submodule.IsTateLattice.of_le`: a submodule containing a lattice, and finitely generated modulo
  it, is a lattice, when addition is separately continuous.
* `Submodule.isTateLattice_iff_fg`: the lattices of a discrete module.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.2.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- A **lattice** in a topological module `M` is an open submodule `L` whose quotient `L ⧸ U` by any
smaller open submodule `U` is finitely generated. The quotient is expressed as the image of `L` in
`M ⧸ U`; see `Submodule.isTateLattice_iff_finite_quotient` for the quotient of `L` itself. -/
structure IsTateLattice (L : Submodule R M) : Prop where
  /-- A lattice is open. -/
  isOpen : IsOpen (L : Set M)
  /-- A lattice is finitely generated modulo every smaller open submodule. -/
  fg_map_mkQ_of_le : ∀ U : Submodule R M, IsOpen (U : Set M) → U ≤ L → (L.map U.mkQ).FG

/-- An open submodule `L` is a lattice when `L ⧸ U` is a finite module for every open submodule
`U ≤ L`. -/
theorem isTateLattice_iff_finite_quotient {L : Submodule R M} :
    L.IsTateLattice ↔ IsOpen (L : Set M) ∧
      ∀ U : Submodule R M, IsOpen (U : Set M) → U ≤ L →
        Module.Finite R (L ⧸ U.comap L.subtype) := by
  have key (U : Submodule R M) :
      (L.map U.mkQ).FG ↔ Module.Finite R (L ⧸ U.comap L.subtype) :=
    Module.Finite.iff_fg.symm.trans
      (Module.Finite.equiv_iff (L.quotientComapSubtypeEquivMapMkQ U)).symm
  exact ⟨fun h ↦ ⟨h.isOpen, fun U hU hUL ↦ (key U).mp (h.fg_map_mkQ_of_le U hU hUL)⟩,
    fun h ↦ ⟨h.1, fun U hU hUL ↦ (key U).mpr (h.2 U hU hUL)⟩⟩

/-- The lattices of a discrete module are its finitely generated submodules. -/
theorem isTateLattice_iff_fg [DiscreteTopology M] {L : Submodule R M} :
    L.IsTateLattice ↔ L.FG := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isOpen_discrete _, fun U _ _ ↦ h.map _⟩⟩
  exact fg_of_fg_map_injective (⊥ : Submodule R M).mkQ
    (LinearMap.ker_eq_bot.mp (ker_mkQ _)) (h.fg_map_mkQ_of_le ⊥ (isOpen_discrete _) bot_le)

namespace IsTateLattice

variable {L L' : Submodule R M}

/-- A lattice is finitely generated modulo every open submodule `U`, whether or not `U` is contained
in it. In particular two lattices are commensurable: each is finitely generated modulo the
other. -/
theorem fg_map_mkQ (hL : L.IsTateLattice) {U : Submodule R M} (hU : IsOpen (U : Set M)) :
    (L.map U.mkQ).FG := by
  have h := hL.fg_map_mkQ_of_le (L ⊓ U) (hL.isOpen.inter hU) inf_le_left
  simpa [← map_comp] using h.map (factor (inf_le_right : L ⊓ U ≤ U))

/-- The image of a lattice under a continuous linear map is finitely generated modulo every open
submodule of the target. -/
theorem fg_map_map_mkQ (hL : L.IsTateLattice) (f : M →L[R] N) {U : Submodule R N}
    (hU : IsOpen (U : Set N)) : ((L.map (f : M →ₗ[R] N)).map U.mkQ).FG := by
  have h := hL.fg_map_mkQ (U := U.comap (f : M →ₗ[R] N)) (hU.preimage f.continuous)
  simpa only [← map_comp, mapQ_mkQ] using h.map (mapQ _ U (f : M →ₗ[R] N) le_rfl)

/-- An open continuous linear map sends lattices to lattices. -/
theorem map (hL : L.IsTateLattice) (f : M →L[R] N) (hf : IsOpenMap f) :
    (L.map (f : M →ₗ[R] N)).IsTateLattice :=
  ⟨hf _ hL.isOpen, fun _ hU _ ↦ hL.fg_map_map_mkQ f hU⟩

/-- A submodule which contains a lattice, and is finitely generated modulo it, is a lattice. -/
theorem of_le [SeparatelyContinuousAdd M] (hL : L.IsTateLattice) (h : L ≤ L')
    (hfg : (L'.map L.mkQ).FG) : L'.IsTateLattice := by
  refine ⟨AddSubgroup.isOpen_mono (H₁ := L.toAddSubgroup) (H₂ := L'.toAddSubgroup) h hL.isOpen,
    fun U hU _ ↦ ?_⟩
  -- `L' ⧸ (L ⊓ U)` is an extension of `L' ⧸ L` by `L ⧸ (L ⊓ U)`.
  have hker : (L.map (L ⊓ U).mkQ).FG := hL.fg_map_mkQ (hL.isOpen.inter hU)
  have hext : (L'.map (L ⊓ U).mkQ).FG := by
    refine fg_of_fg_map_of_fg_inf_ker (mapQ (L ⊓ U) L .id inf_le_left) ?_ ?_
    · rwa [← map_comp, mapQ_mkQ, LinearMap.comp_id]
    · rwa [ker_mapQ, comap_id, inf_eq_right.mpr (map_mono h)]
  simpa [← map_comp] using hext.map (factor (inf_le_right : L ⊓ U ≤ U))

/-- The sum of two lattices is a lattice. -/
theorem sup [SeparatelyContinuousAdd M] (hL : L.IsTateLattice) (hL' : L'.IsTateLattice) :
    (L ⊔ L').IsTateLattice :=
  hL.of_le le_sup_left (by simpa [map_sup] using hL'.fg_map_mkQ hL.isOpen)

/-- The sum of a lattice and a finitely generated submodule is a lattice. In particular, every
element lies in a lattice as soon as there is one. -/
theorem sup_of_fg [SeparatelyContinuousAdd M] (hL : L.IsTateLattice) (hL' : L'.FG) :
    (L ⊔ L').IsTateLattice :=
  hL.of_le le_sup_left (by simpa [map_sup] using hL'.map L.mkQ)

/-- The product of two lattices is a lattice. -/
theorem prod {L' : Submodule R N} (hL : L.IsTateLattice) (hL' : L'.IsTateLattice) :
    (L.prod L').IsTateLattice := by
  refine ⟨hL.isOpen.prod hL'.isOpen, fun U hU _ ↦ ?_⟩
  rw [LinearMap.prod_eq_sup_map, map_sup]
  exact (hL.fg_map_map_mkQ (.inl R M N) hU).sup (hL'.fg_map_map_mkQ (.inr R M N) hU)

end IsTateLattice

end Submodule
