/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian

/-!
# Families of projective covers of simple modules

Over an Artinian ring `A`, projective covers of the members of an exhaustive family of pairwise
nonisomorphic simple modules form an exhaustive family of pairwise nonisomorphic indecomposable
projectives. Over a finite-dimensional algebra this yields indexed families of both kinds over the
same `Fin n`, the input to the projective-simple basis and Cartan matrix API.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Artin.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license (its first section only).

## Main declarations

- `TauCeti.pairwise_isEmpty_linearEquiv_of_isProjectiveCover`: projective covers of pairwise
  nonisomorphic simples are pairwise nonisomorphic.
- `TauCeti.isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover`: projective covers of
  an exhaustive simple family form an exhaustive indecomposable projective family.
- `TauCeti.exists_exhaustiveProjectiveSimpleSystem`: existence of matched exhaustive families over
  a finite-dimensional algebra.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- Projective covers of pairwise nonisomorphic simple modules are pairwise nonisomorphic: an
isomorphism `P i ≃ P j` descends along the cover of `P i` to a nonzero, hence bijective, map
`S i → S j`. -/
theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover {A : Type u} [Ring A] {n : ℕ}
    {P : Fin n → (finiteProjectiveModules A).FullSubcategory} {S : Fin n → FGModuleCat.{u} A}
    [∀ i, IsSimpleModule A (S i)] {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i))
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := (hπ i).exists_comp_eq (π j ∘ₗ e.toLinearMap)
  have hψ0 : ψ ≠ 0 := by
    rintro rfl
    have hsurj : Function.Surjective (π j ∘ₗ e.toLinearMap) :=
      (hπ j).surjective.comp e.surjective
    have : Nontrivial (S j).obj := IsSimpleModule.nontrivial A (S j).obj
    obtain ⟨y, hy⟩ := exists_ne (0 : (S j).obj)
    obtain ⟨x, rfl⟩ := hsurj y
    exact hy (by simpa using (LinearMap.congr_fun hψ x).symm)
  exact (hSnoniso hij).false (LinearEquiv.ofBijective ψ (LinearMap.bijective_of_ne_zero hψ0))

/-- Over an Artinian ring, projective covers of an exhaustive family of simple modules form an
exhaustive family of indecomposable projectives. -/
theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover {A : Type u}
    [Ring A] [IsArtinianRing A] {n : ℕ} {P : Fin n → (finiteProjectiveModules A).FullSubcategory}
    {S : Fin n → FGModuleCat.{u} A} {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i)) (hSexhaustive : IsExhaustiveSimpleFamily S) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  have hfin : IsFiniteLength A X.obj :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hhead : IsSimpleModule A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj)) :=
    hX.isSimpleModule_quotient_jacobson_smul_top hfin
  obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj))) hhead
  have hmkQ : IsProjectiveCover (Ring.jacobson A • (⊤ : Submodule A X.obj)).mkQ :=
    isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  have heS_ker : IsSuperfluous (LinearMap.ker eS.toLinearMap) := by
    rw [LinearEquiv.ker]; exact isSuperfluous_bot
  obtain ⟨eP, -⟩ := (hmkQ.comp eS.surjective heS_ker).exists_linearEquiv (hπ i)
  exact ⟨i, ⟨eP⟩⟩

/-- A finite-dimensional algebra has exhaustive, pairwise nonisomorphic families of
indecomposable projectives and of simple modules, indexed by the same `Fin n`. -/
theorem exists_exhaustiveProjectiveSimpleSystem (A : Type u) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    ∃ (n : ℕ) (P : Fin n → (finiteProjectiveModules A).FullSubcategory)
      (S : Fin n → FGModuleCat.{u} A) (_ : ∀ i, IsSimpleModule A (S i)),
      (∀ i, IsIndecomposableModule A (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) ∧
      IsExhaustiveSimpleFamily S := by
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily A
  let : ∀ i, IsSimpleModule A (S i) := hS
  choose Psub hcov using fun i : Fin n ↦ exists_isProjectiveCover_of_finite k A (S i).obj
  let P : Fin n → (finiteProjectiveModules A).FullSubcategory := fun i ↦
    have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    ⟨ModuleCat.of A ↥(Psub i),
      finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, (P i).obj →ₗ[A] (S i).obj := fun i ↦
    Finsupp.linearCombination A id ∘ₗ (Psub i).subtype
  have hπ : ∀ i, IsProjectiveCover (π i) := fun i ↦
    ⟨(finiteProjectiveModules_iff.mp (P i).property).2, (hcov i).surjective,
      (hcov i).isSuperfluous_ker⟩
  exact ⟨n, P, S, hS, fun i ↦ (hπ i).isIndecomposableModule,
    pairwise_isEmpty_linearEquiv_of_isProjectiveCover hπ hSnoniso,
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hπ hSexhaustive, hSnoniso,
    hSexhaustive⟩

end TauCeti
