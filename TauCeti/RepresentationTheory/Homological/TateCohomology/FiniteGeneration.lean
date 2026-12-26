/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Finiteness of Tate cohomology for finitely generated representations

For a finite group acting linearly on a Noetherian module, Tate cohomology is finitely generated in
every degree, because the terms of the Tate complex are Noetherian. For a finitely
generated abelian group it is then finite, because the group order kills it. These finiteness
results allow Herbrand quotients of arithmetic lattices, in particular the `S`-units, to be used
without separate finiteness assumptions.

## Main results

* `TauCeti.TateCohomology.moduleFinite_tateCohomology`: finite generation for a Noetherian module.
* `TauCeti.TateCohomology.finite_tateCohomology_of_moduleFinite`: finiteness for a finitely
  generated abelian group.
-/

public noncomputable section

universe u

open CategoryTheory

namespace TauCeti.TateCohomology

/-- Tate cohomology of a representation of a finite group on a Noetherian module is finitely
generated in every degree. -/
theorem moduleFinite_tateCohomology {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (M : Rep R G) [IsNoetherian R M] (n : ℤ) : Module.Finite R (tateCohomology M n) := by
  -- Mathlib states no lemma which names the carriers of the terms, so `change` exposes them.
  have : IsNoetherian R ((tateComplex M).sc n).X₂ := by
    rcases n with n | n
    · -- the term is by definition the module of functions
      change IsNoetherian R ((Fin n → G) → M)
      infer_instance
    · -- the term is by definition the module of finitely supported functions
      change IsNoetherian R ((Fin n → G) →₀ M)
      exact isNoetherian_of_linearEquiv (Finsupp.linearEquivFunOnFinite R M (Fin n → G)).symm
  exact ((tateComplex M).sc n).finite_homology

/-- Tate cohomology of a finitely generated integral representation of a finite group is finite in
every degree. -/
theorem finite_tateCohomology_of_moduleFinite {G : Type} [Group G] [Fintype G] (M : Rep ℤ G)
    [Module.Finite ℤ M] (n : ℤ) : Finite (tateCohomology M n) := by
  have hfg := moduleFinite_tateCohomology M n
  -- The categorical cohomology object and its additive group carry the unique integer module
  -- structure by different instance paths.
  have hmod : (tateCohomology M n).isModule = (AddCommGroup.toIntModule _) :=
    Subsingleton.elim _ _
  rw [hmod] at hfg
  exact AddCommGroup.finite_of_fg_isAddTorsion _
    (hG' := Module.Finite.iff_addGroup_fg.mp hfg) (isAddTorsion_tateCohomology M _)

end TauCeti.TateCohomology
