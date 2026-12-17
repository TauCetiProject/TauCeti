/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

import TauCeti.Algebra.Module.ProjectiveCover.Existence
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Families of projective covers of simple modules

Over an Artinian ring `A`, the labelled projective covers supplied by
`TauCeti.LabelledCovers.exists_fin` bundle into matched indexed families of indecomposable
projectives and of simple modules over the same `Fin n`, together with their cover maps, the
input to the projective-simple basis and Cartan matrix API.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Artin.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license (its first section only).

## Main declarations

- `TauCeti.exists_exhaustiveProjectiveSimpleSystem`: existence of matched exhaustive families and
  projective cover maps over an Artinian ring, bundled from
  `TauCeti.LabelledCovers.exists_fin`.
-/

public section

namespace TauCeti

universe u

/-- An Artinian ring has exhaustive, pairwise nonisomorphic families of indecomposable
projectives and of simple modules, indexed by the same `Fin n`, together with projective cover
maps `π i : (P i).obj →ₗ[A] (S i).obj` matching the two families index by index. -/
theorem exists_exhaustiveProjectiveSimpleSystem (A : Type u) [Ring A] [IsArtinianRing A] :
    ∃ (n : ℕ) (P : Fin n → (finiteProjectiveModules A).FullSubcategory)
      (S : Fin n → FGModuleCat.{u} A) (_ : ∀ i, IsSimpleModule A (S i))
      (π : ∀ i, (P i).obj →ₗ[A] (S i).obj) (_ : ∀ i, IsProjectiveCover (π i)),
      (∀ i, IsIndecomposableModule A (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) ∧
      IsExhaustiveSimpleFamily S := by
  have : Small.{u} A := ⟨⟨A, ⟨Equiv.refl A⟩⟩⟩
  obtain ⟨n, ⟨D⟩⟩ := TauCeti.LabelledCovers.exists_fin.{u, u} (R := A)
  let P : Fin n → (finiteProjectiveModules A).FullSubcategory := fun i ↦
    ⟨D.P i, finiteProjectiveModules_iff.mpr ⟨(D.cover i).finite, (D.cover i).projective⟩⟩
  let S : Fin n → FGModuleCat.{u} A := fun i ↦
    ⟨D.L i, (ModuleCat.isFG_iff _).mpr
      (Module.Finite.of_surjective (D.projection i).hom (D.cover i).surjective)⟩
  let π : ∀ i, (P i).obj →ₗ[A] (S i).obj := fun i ↦ (D.projection i).hom
  have hπ : ∀ i, IsProjectiveCover (π i) := fun i ↦ D.cover i
  have hS : ∀ i, IsSimpleModule A (S i) :=
    fun i ↦ simple_iff_isSimpleModule.mp (D.simple i)
  refine ⟨n, P, S, hS, π, hπ, fun i ↦ (hπ i).isIndecomposableModule, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact ⟨fun e ↦ hij ((D.nonempty_iso_projective_iff i j).mp ⟨e.toModuleIso⟩)⟩
  · rw [isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    obtain ⟨i, ⟨e⟩, -⟩ := (D.existsUnique_nonempty_iso_projective_iff X.obj).mpr
      ⟨(finiteProjectiveModules_iff.mp X.property).1,
        (finiteProjectiveModules_iff.mp X.property).2, hX⟩
    exact ⟨i, ⟨e.toLinearEquiv⟩⟩
  · intro i j hij
    exact ⟨fun e ↦ hij (D.distinct i j ⟨e.toModuleIso⟩)⟩
  · rw [isExhaustiveSimpleFamily_iff]
    intro Y hY
    have : CategoryTheory.Simple (ModuleCat.of A Y.obj) :=
      simple_iff_isSimpleModule.mpr hY
    obtain ⟨i, ⟨a⟩⟩ := D.complete (ModuleCat.of A Y.obj)
    exact ⟨i, ⟨a.toLinearEquiv⟩⟩

end TauCeti
