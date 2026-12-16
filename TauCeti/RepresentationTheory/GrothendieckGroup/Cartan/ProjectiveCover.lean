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
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Families of projective covers of simple modules

Over any ring `A`, projective covers of the members of an exhaustive family of pairwise
nonisomorphic simple modules form an exhaustive family of pairwise nonisomorphic indecomposable
projectives. Over an Artinian ring this yields matched indexed families of both kinds over the
same `Fin n`, together with their cover maps, the input to the projective-simple basis and Cartan
matrix API.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Artin.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license (its first section only).

## Main declarations

- `TauCeti.pairwise_isEmpty_linearEquiv_of_isProjectiveCover`: projective covers of pairwise
  nonisomorphic simples are pairwise nonisomorphic.
- `TauCeti.isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover`: projective covers of
  an exhaustive simple family form an exhaustive indecomposable projective family.
- `TauCeti.exists_exhaustiveProjectiveSimpleSystem`: existence of matched exhaustive families and
  projective cover maps over an Artinian ring.
-/

public section

namespace TauCeti

universe u

/-- Projective covers of pairwise nonisomorphic simple modules are pairwise nonisomorphic: an
isomorphism `P i ≃ P j` descends along the cover of `P i` to a nonzero, hence bijective, map
`S i → S j`. -/
theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover {A : Type u} [Ring A] {I : Type*}
    {P : I → (finiteProjectiveModules A).FullSubcategory} {S : I → FGModuleCat.{u} A}
    [∀ i, IsSimpleModule A (S i)] {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i))
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := (hπ i).exists_comp_eq (π j ∘ₗ e.toLinearMap)
  have hsurj : Function.Surjective (π j ∘ₗ e.toLinearMap) :=
    (hπ j).surjective.comp e.surjective
  have : Nontrivial (S j).obj := IsSimpleModule.nontrivial A (S j).obj
  rw [TauCeti.hom_eq_zero_of_isEmpty_linearEquiv (hSnoniso hij) ψ, LinearMap.zero_comp] at hψ
  exact LinearMap.ne_zero_of_surjective hsurj hψ.symm

/-- Projective covers of an exhaustive family of simple modules form an exhaustive family of
indecomposable projectives, over any ring: a finitely generated indecomposable projective
`X` has a simple quotient, which is some `S i`; the surjection of `X` onto the cover `P i`
and a lift of the cover map back to `X` compose to a bijective endomorphism of `P i` by
minimality of the cover, and indecomposability of `X` then makes the lift itself
bijective. -/
theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover {A : Type u}
    [Ring A] {I : Type*}
    {P : I → (finiteProjectiveModules A).FullSubcategory}
    {S : I → FGModuleCat.{u} A} {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i)) (hSexhaustive : IsExhaustiveSimpleFamily S) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  have hfin : Module.Finite A X.obj := (finiteProjectiveModules_iff.mp X.property).1
  have hproj : Module.Projective A X.obj := (finiteProjectiveModules_iff.mp X.property).2
  have hnt : Nontrivial X.obj := hX.nontrivial
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A X.obj)).resolve_left
    bot_ne_top
  have hsimple : IsSimpleModule A (X.obj ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of A (X.obj ⧸ N)) hsimple
  let q' : X.obj →ₗ[A] (S i).obj := eS.toLinearMap ∘ₗ N.mkQ
  have hq' : Function.Surjective q' :=
    eS.surjective.comp (Submodule.mkQ_surjective (p := N))
  have hprojP : Module.Projective A (P i).obj := (hπ i).projective
  obtain ⟨t, ht⟩ := Module.projective_lifting_property q' (π i) hq'
  obtain ⟨h, hh, -⟩ := (hπ i).exists_surjective hq'
  have hht : Function.Bijective (h ∘ₗ t) := by
    apply (hπ i).bijective_of_comp_eq (hπ i)
    rw [← LinearMap.comp_assoc, hh, ht]
  have hSi : IsSimpleModule A (S i).obj := eS.isSimpleModule_iff.mp hsimple
  have hntP : Nontrivial (P i).obj := by
    have : Nontrivial (S i).obj := IsSimpleModule.nontrivial A (S i).obj
    exact (hπ i).surjective.nontrivial
  have htbij : Function.Bijective t := hX.bijective_of_bijective_comp hht
  exact ⟨i, ⟨(LinearEquiv.ofBijective t htbij).symm⟩⟩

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
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily A
  let : ∀ i, IsSimpleModule A (S i) := hS
  choose Psub hcov using fun i : Fin n ↦ exists_isProjectiveCover A (S i).obj
  let P : Fin n → (finiteProjectiveModules A).FullSubcategory := fun i ↦
    have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    ⟨ModuleCat.of A ↥(Psub i),
      finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, (P i).obj →ₗ[A] (S i).obj := fun i ↦
    Finsupp.linearCombination A id ∘ₗ (Psub i).subtype
  have hπ : ∀ i, IsProjectiveCover (π i) := fun i ↦
    ⟨(finiteProjectiveModules_iff.mp (P i).property).2, (hcov i).surjective,
      (hcov i).isSuperfluous_ker⟩
  exact ⟨n, P, S, hS, π, hπ, fun i ↦ (hπ i).isIndecomposableModule,
    pairwise_isEmpty_linearEquiv_of_isProjectiveCover hπ hSnoniso,
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hπ hSexhaustive, hSnoniso,
    hSexhaustive⟩

end TauCeti
