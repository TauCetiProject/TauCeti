/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Hom
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import Mathlib.RepresentationTheory.FinGroupCharZero
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
import TauCeti.RepresentationTheory.Maschke

/-!
# Intertwiner dimensions and characters over a semisimple group algebra

Let `K` be a field in which the order of the finite group `G` is invertible, and let `(σ c)` be a
finite complete family of pairwise inequivalent irreducible representations of `G` over `K`, each
with endomorphism ring `K`. Then every finite-dimensional representation is determined, through
its intertwiners into the `σ c`, by its multiplicities:

* the multiplicity of `σ c` in `ρ` is `dim Hom_G(ρ, σ c)`;
* `dim Hom_G(ρ, τ) = ∑ c, dim Hom_G(ρ, σ c) · dim Hom_G(τ, σ c)`;
* the character of `ρ` is `∑ c, dim Hom_G(ρ, σ c) • χ c`.

## Main results

* `Representation.jordanHolderMultiplicity_eq_finrank_intertwiningMap`: multiplicities of
  absolutely simple representations are intertwiner dimensions.
* `Representation.finrank_intertwiningMap_eq_sum_mul`: intertwiner dimensions expanded in the
  irreducible representations.
* `Representation.character_eq_sum_finrank_intertwiningMap_nsmul`: characters expanded in the
  irreducible characters.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace Representation

open TauCeti

universe u v

variable {K G : Type u} [Field K] [Group G] [NeZero (Nat.card G : K)]
  {κ : Type v} {U : κ → Type u} [∀ c, AddCommGroup (U c)] [∀ c, Module K (U c)]
  [∀ c, FiniteDimensional K (U c)] (σ : ∀ c, Representation K G (U c))
  [∀ c, (σ c).IsIrreducible]
  {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- When `|G|` is invertible, the multiplicity of an absolutely simple representation is the
dimension of the space of intertwiners into it. -/
theorem jordanHolderMultiplicity_eq_finrank_intertwiningMap (ρ : Representation K G V)
    (τ : Representation K G W) [τ.IsIrreducible]
    (hτ : Module.finrank K (Module.End K[G] τ.asModule) = 1) :
    jordanHolderMultiplicity K[G] ρ.asModule τ.asModule =
      Module.finrank K (IntertwiningMap ρ τ) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsSimpleModule K[G] τ.asModule :=
    (irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
  have := Module.projective_of_isSemisimpleRing K[G] τ.asModule
  rw [finrank_intertwiningMap_comm, (IntertwiningMap.equivLinearMapAsModule τ ρ).finrank_eq]
  exact ((isProjectiveCover_id (R := K[G]) (M := τ.asModule)
    ).finrank_linearMap_eq_jordanHolderMultiplicity hτ _).symm

omit [NeZero (Nat.card G : K)] [∀ c, FiniteDimensional K (U c)] [∀ c, (σ c).IsIrreducible] in
/-- Pairwise inequivalent representations give pairwise non-isomorphic bundled modules
`(σ c).asModuleFG`. -/
private theorem pairwise_isEmpty_asModuleFG_linearEquiv [∀ c, Module.Finite K[G] (σ c).asModule]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d))) :
    Pairwise fun c d ↦
      IsEmpty (((σ c).asModuleFG : Type u) ≃ₗ[K[G]] ((σ d).asModuleFG : Type u)) :=
  -- The carrier of `(σ c).asModuleFG = FGModuleCat.of K[G] (σ c).asModule` is `(σ c).asModule`.
  fun c d hcd ↦ show IsEmpty ((σ c).asModule ≃ₗ[K[G]] (σ d).asModule) from
    TauCeti.Representation.isEmpty_equiv_iff.mp (hσ hcd)

/-- **Intertwiner dimensions through a complete family of absolutely simple representations.**
When `|G|` is invertible in `K` and `(σ c)` is a finite complete family of pairwise inequivalent
irreducible representations with one-dimensional endomorphism rings,
`dim Hom_G(ρ, τ) = ∑ c, dim Hom_G(ρ, σ c) · dim Hom_G(τ, σ c)`. -/
theorem finrank_intertwiningMap_eq_sum_mul [Fintype κ]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d)))
    (hcomp : ∀ (V' : Type u) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V'), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c)))
    (hend : ∀ c, Module.finrank K (Module.End K[G] (σ c).asModule) = 1)
    (ρ : Representation K G V) (τ : Representation K G W) :
    Module.finrank K (IntertwiningMap ρ τ) =
      ∑ c, Module.finrank K (IntertwiningMap ρ (σ c)) *
        Module.finrank K (IntertwiningMap τ (σ c)) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsArtinianRing K[G] := .of_finite K _
  have (c : κ) : IsSimpleModule K[G] (asModuleFG (σ c)) :=
    (irreducible_iff_isSimpleModule_asModule (σ c)).mp inferInstance
  have := Module.projective_of_isSemisimpleRing K[G] ρ.asModule
  -- The `K`-module structure and scalar tower of `(σ c).asModule`, transported to the bundled
  -- module `(σ c).asModuleFG`, which has the same carrier.
  let (c : κ) : Module K (asModuleFG (σ c)) := inferInstanceAs (Module K (σ c).asModule)
  have (c : κ) : IsScalarTower K K[G] (asModuleFG (σ c)) :=
    inferInstanceAs (IsScalarTower K K[G] (σ c).asModule)
  rw [(IntertwiningMap.equivLinearMapAsModule ρ τ).finrank_eq,
    finrank_linearMap_eq_sum_jordanHolderMultiplicity_mul (fun c ↦ asModuleFG (σ c))
      (pairwise_isEmpty_asModuleFG_linearEquiv σ hσ)
      (isExhaustiveSimpleFamily_asModuleFG σ hcomp) K ρ.asModule τ.asModule]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm, (IntertwiningMap.equivLinearMapAsModule ρ (σ c)).finrank_eq,
    ← jordanHolderMultiplicity_eq_finrank_intertwiningMap τ (σ c) (hend c)]

/-- **Expansion of a character in the irreducible characters.** When `|G|` is invertible in `K`,
the character of a finite-dimensional representation `ρ` of `G` is
`∑ c, dim Hom_G(ρ, σ c) • χ c`, for a finite complete family `(σ c)` of pairwise inequivalent
irreducible representations with one-dimensional endomorphism rings and characters `χ c`. -/
theorem character_eq_sum_finrank_intertwiningMap_nsmul [Fintype κ]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d)))
    (hcomp : ∀ (V' : Type u) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V'), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c)))
    (hend : ∀ c, Module.finrank K (Module.End K[G] (σ c).asModule) = 1)
    (ρ : Representation K G V) :
    ρ.character = ∑ c, Module.finrank K (IntertwiningMap ρ (σ c)) • (σ c).character := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsArtinianRing K[G] := .of_finite K _
  have (c : κ) : IsSimpleModule K[G] (asModuleFG (σ c)) :=
    (irreducible_iff_isSimpleModule_asModule (σ c)).mp inferInstance
  -- The character is additive on short exact sequences, so it descends to `G₀(K[G])`.
  let χ : ExactK0 (finiteModulesExactStructure K[G]) →+ (G → K) :=
    liftFDRepK0 (fun V : FDRep K G ↦ V.character) fun {S} hS ↦ by
      rw [FDRep.char_iso hS.splittingOfProjective.isoBinaryBiproduct, FDRep.char_biprod]
  have hχ {V' : Type u} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V') : χ (ExactK0.of (asModuleFG σ')) = σ'.character :=
    liftFDRepK0_of _ _ (FDRep.of σ')
  have hnoniso := pairwise_isEmpty_asModuleFG_linearEquiv σ hσ
  have hexh := isExhaustiveSimpleFamily_asModuleFG σ hcomp
  have h := congrArg χ ((simpleClassBasis (fun c ↦ asModuleFG (σ c)) hnoniso hexh).sum_repr
    (ExactK0.of (asModuleFG ρ)))
  rw [map_sum, hχ] at h
  refine h.symm.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [map_zsmul, ← natCast_zsmul, ← jordanHolderMultiplicity_eq_finrank_intertwiningMap ρ (σ c)
    (hend c)]
  exact congrArg₂ (· • ·)
    ((simpleClassBasis_repr_apply _ hnoniso hexh _ c).trans (jordanHolderCoordinate_of _ _ _))
    ((congrArg χ (simpleClassBasis_apply _ hnoniso hexh c)).trans (hχ (σ c)))

end Representation
