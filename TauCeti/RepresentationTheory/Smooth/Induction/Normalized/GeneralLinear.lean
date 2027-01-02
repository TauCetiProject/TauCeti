/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.LeviModulus
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Normalized parabolic induction for the standard parabolic subgroups of `GL m F`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring with a chosen unit `r` such that `r² = q`. A ranking `b` of the index type `m`
defines the standard parabolic subgroup `P = M ⋉ N` of `GL m F` of block upper triangular matrices.
This file specializes normalized parabolic induction `TauCeti.SmoothRep.normalizedParabolicInd` to
`P`, with the projection `TauCeti.continuousLeviProjection` onto the block diagonal matrices `M`.

The hypotheses of the general theory hold here. The modulus of conjugation on `N` is a power of `q`,
the quotient `GL m F ⧸ P` is compact, so the functor is exact over every `A`, and the modulus
character of a smaller standard parabolic subgroup `Q ≤ P` is the product of those of `P` and of
`Q ∩ M`, so induction is transitive.

## Main definitions

* `TauCeti.SmoothRep.normalizedInflationGL A b r`: inflation from the Levi subgroup of `b` to `P`,
  twisted by `δ_P^{1/2}`. Normalized parabolic induction is smooth induction of this.
* `TauCeti.SmoothRep.normalizedParabolicIndGL A b r`: normalized parabolic induction from the Levi
  subgroup of `b` to `GL m F`.
* `TauCeti.SmoothRep.normalizedParabolicIndGLMk`: the vector given by a smooth function with the
  covariance under the parabolic subgroup.
* `TauCeti.SmoothRep.normalizedParabolicIndLevi A h r`: for a ranking `b'` finer than `b`,
  normalized parabolic induction from the Levi subgroup of `b'` to that of `b`.
* `TauCeti.SmoothRep.normalizedParabolicIndGLCompIso`: transitivity,
  `i_P^G ∘ i_{Q ∩ M}^M ≅ i_Q^G`.

## Main results

* `TauCeti.SmoothRep.normalizedParabolicIndGL_obj_apply_mul`: the covariance
  `f (p * g) = δ_P^{1/2}(p) • σ (φ p) (f g)`.
* `TauCeti.SmoothRep.preservesHomology_normalizedParabolicIndGL`: the functor is exact.
* `TauCeti.SmoothRep.isAdmissible_normalizedParabolicIndGL_obj`: the functor preserves
  admissibility.
* `TauCeti.SmoothRep.normalizedInflationGL_obj_ρ_apply`,
  `TauCeti.SmoothRep.normalizedInflationGL_obj_ρ_eq_one_of_mem_unitriangularSubgroup`: an
  element `p` of `P` acts on `δ_P^{1/2} ⊗ σ` by `δ_P^{1/2}(p) σ(φ p)`, and trivially if it is in
  `N`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
-/

public section

open CategoryTheory Matrix ValuativeRel

namespace TauCeti.SmoothRep

universe u v v' w

variable (A : Type u) [CommRing A] {m : Type v'} [Fintype m] [DecidableEq m] {α β : Type*}
  [LinearOrder α] [LinearOrder β] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Normalized parabolic induction for `GL m F`** from the standard parabolic subgroup of block
upper triangular matrices for the ranking `b`. A smooth representation `σ` of the block diagonal
matrices is inflated to the parabolic subgroup, twisted by the square root of the modulus character
and smoothly induced to `GL m F`. Here `r` is a unit of `A` with `r² = q`, for the order `q` of the
residue field of `F`. -/
noncomputable abbrev normalizedParabolicIndGL (b : m → α) (r : Aˣ) :
    SmoothRep.{max v v' w} A (leviSubgroup b F) ⥤ SmoothRep.{max v v' w} A (GL m F) :=
  normalizedParabolicInd.{u, max v v', max v v', w} A (continuousLeviProjection b F)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r

/-- **Normalized inflation for `GL m F`**: a smooth representation `σ` of the block diagonal
matrices is inflated to the standard parabolic subgroup `P` and twisted by the square root of the
modulus character, for a unit `r` with `r² = q`. This is the representation `δ_P^{1/2} ⊗ σ` of `P`
from which the normalized parabolic induction of `σ` is smoothly induced
(`TauCeti.SmoothRep.normalizedParabolicIndGL_eq_comp_indFunctor`). -/
noncomputable abbrev normalizedInflationGL (b : m → α) (r : Aˣ) :
    SmoothRep.{max v v' w} A (leviSubgroup b F) ⥤
      SmoothRep.{max v v' w} A (blockTriangularGroup F b) :=
  resFunctor A (continuousLeviProjection b F) ⋙ twist _ (Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)

/-- Normalized parabolic induction is normalized inflation followed by smooth induction. -/
theorem normalizedParabolicIndGL_eq_comp_indFunctor (b : m → α) (r : Aˣ) :
    normalizedParabolicIndGL.{u, v, v', w} A (F := F) b r =
      normalizedInflationGL.{u, v, v', w} A b r ⋙
        indFunctor.{u, max v v', w} A (blockTriangularGroup F b) :=
  rfl

/-- **Normalized parabolic induction between standard Levi subgroups of `GL m F`.** Let `b'` be a
ranking finer than `b`, and let `M` be the Levi subgroup of `b`. The block upper triangular matrices
for `b'` in `M` form a parabolic subgroup of `M`, whose Levi subgroup is that of `b'`. This is
normalized parabolic induction for this parabolic subgroup. -/
noncomputable abbrev normalizedParabolicIndLevi {b : m → α} {b' : m → β}
    (h : ∀ i j, b i < b j → b' i < b' j) (r : Aˣ) :
    SmoothRep.{max v v' w} A (leviSubgroup b' F) ⥤ SmoothRep.{max v v' w} A (leviSubgroup b F) :=
  normalizedParabolicInd.{u, max v v', max v v', w} A (leviSubgroupLeviProjection F b' b)
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) r

variable {A} {b : m → α} (r : Aˣ)

/-- An element `p` of `P` acts on `δ_P^{1/2} ⊗ σ` by `δ_P^{1/2}(p) σ(φ p)`, where `φ p` is the block
diagonal part of `p`. -/
theorem normalizedInflationGL_obj_ρ_apply (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (p : blockTriangularGroup F b) :
    ((normalizedInflationGL.{u, v, v', w} A b r).obj W).obj.ρ p =
      (blockModulusChar F b r p : A) • W.obj.ρ (leviProjection b F p) := by
  rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply]
  -- Inflation and twisting only change the action, so both sides are endomorphisms of `W.obj`.
  exact LinearMap.ext fun v ↦ twist_obj_obj_ρ_apply _
    (Subgroup.isSmoothCharacter_modulusChar _ _ _ r)
    ((resFunctor A (continuousLeviProjection b F)).obj W) p v

/-- The unipotent radical `N` of `P` acts trivially on `δ_P^{1/2} ⊗ σ`. -/
theorem normalizedInflationGL_obj_ρ_eq_one_of_mem_unitriangularSubgroup
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    {p : blockTriangularGroup F b} (hp : (p : GL m F) ∈ unitriangularSubgroup b F) :
    ((normalizedInflationGL.{u, v, v', w} A b r).obj W).obj.ρ p = 1 := by
  rw [normalizedInflationGL_obj_ρ_apply, (leviProjection_eq_one_iff p).2 hp, map_one,
    Units.blockModulusChar_eq_one_of_mem_unitriangularSubgroup r hp, Units.val_one]
  -- Inflation and twisting keep the module `W.obj`, so both sides are its identity map.
  exact one_smul A (1 : Module.End A W.obj)

/-- The representation `δ_P^{1/2} ⊗ σ` has the module of `σ`, so it is finitely generated if `σ`
is. -/
instance finite_normalizedInflationGL_obj (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    [Module.Finite A W.obj] :
    Module.Finite A ((normalizedInflationGL.{u, v, v', w} A b r).obj W).obj :=
  -- Inflation and twisting only change the action.
  inferInstanceAs (Module.Finite A W.obj)

/-- A vector `f` of the normalized parabolic induction of `σ` satisfies
`f (p * g) = δ_P^{1/2}(p) • σ (φ p) (f g)`, where `φ p` is the block diagonal part of `p`. -/
theorem normalizedParabolicIndGL_obj_apply_mul (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj) (p : blockTriangularGroup F b)
    (g : GL m F) :
    f.val.val (p * g) =
      blockModulusChar F b r p • W.obj.ρ (leviProjection b F p) (f.val.val g) := by
  rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply]
  exact twistedParabolicInd_obj_apply_mul.{u, max v v', max v v', w} _ _ W f p g

/-- A vector of a normalized parabolic induction is right invariant under an open subgroup. -/
theorem isOpen_rightTranslationStabilizer_normalizedParabolicIndGL_obj
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj) :
    IsOpen (rightTranslationStabilizer f.val.val : Set (GL m F)) :=
  isOpen_rightTranslationStabilizer_twistedParabolicInd_obj.{u, max v v', max v v', w} _ _ W f

/-- **Construction of vectors of normalized parabolic induction.** A function `f : GL m F → σ` with
`f (p * g) = δ_P^{1/2}(p) • σ (φ p) (f g)`, where `φ p` is the block diagonal part of `p`, which is
right invariant under an open subgroup, is a vector of the normalized parabolic induction of `σ`. -/
noncomputable def normalizedParabolicIndGLMk (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (f : GL m F → W.obj) (hf : ∀ (p : blockTriangularGroup F b) (g : GL m F),
      f (p * g) = blockModulusChar F b r p • W.obj.ρ (leviProjection b F p) (f g))
    (hf' : IsOpen (rightTranslationStabilizer f : Set (GL m F))) :
    ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj :=
  twistedParabolicIndMk.{u, max v v', max v v', w} _ _ W f (fun p g ↦ by
    rw [continuousLeviProjection_apply, ← Units.blockModulusChar_def]
    exact hf p g) hf'

/-- The function underlying `normalizedParabolicIndGLMk r W f hf hf'` is `f`. -/
@[simp]
theorem normalizedParabolicIndGLMk_val_val (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (f : GL m F → W.obj) (hf : ∀ (p : blockTriangularGroup F b) (g : GL m F),
      f (p * g) = blockModulusChar F b r p • W.obj.ρ (leviProjection b F p) (f g))
    (hf' : IsOpen (rightTranslationStabilizer f : Set (GL m F))) :
    (normalizedParabolicIndGLMk.{u, v, v', w} r W f hf hf').val.val = f :=
  twistedParabolicIndMk_val_val.{u, max v v', max v v', w} ..

/-- The group `GL m F` acts on a normalized parabolic induction by right translation. -/
theorem normalizedParabolicIndGL_obj_ρ_apply_val_val
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) (g : GL m F)
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj) (x : GL m F) :
    (((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj.ρ g f).val.val x =
      f.val.val (x * g) :=
  twistedParabolicInd_obj_ρ_apply_val_val.{u, max v v', max v v', w} _ _ W g f x

/-- **Normalized parabolic induction for `GL m F` is exact**, over every commutative ring of
coefficients with a chosen square root of `q`. -/
instance preservesHomology_normalizedParabolicIndGL :
    (normalizedParabolicIndGL.{u, v, v', w} A (F := F) b r).PreservesHomology :=
  -- Instance search does not unify the universe `max v v'`, so the instance is given here.
  have := preservesHomology_indFunctor_of_compactSpace.{u, max v v', w} (A := A)
    (H := blockTriangularGroup F b)
  preservesHomology_twistedParabolicInd.{u, max v v', max v v', w} _ _

/-- **Normalized parabolic induction for `GL m F` preserves admissibility**, over every commutative
ring of coefficients. -/
instance isAdmissible_normalizedParabolicIndGL_obj
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) [W.obj.ρ.IsAdmissible] :
    ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj.ρ.IsAdmissible :=
  isAdmissible_normalizedParabolicInd_obj.{u, max v v', max v v', w} W
    isClosed_blockTriangularGroup isOpenQuotientMap_continuousLeviProjection.isOpenMap _ _ _ r

section Transitivity

variable {b' : m → β} (h : ∀ i j, b i < b j → b' i < b' j)

variable (A) in
/-- **Transitivity of normalized parabolic induction for `GL m F`.** Let `b'` be a ranking finer
than `b`. Normalized parabolic induction from the Levi subgroup of `b'` to that of `b`, followed by
normalized parabolic induction to `GL m F`, is normalized parabolic induction from the Levi subgroup
of `b'` to `GL m F`. The three functors use the same square root `r` of `q`. -/
noncomputable def normalizedParabolicIndGLCompIso :
    normalizedParabolicIndLevi.{u, v, v', w} A (F := F) h r ⋙
        normalizedParabolicIndGL.{u, v, v', w} A b r ≅
      normalizedParabolicIndGL.{u, v, v', w} A b' r :=
  normalizedParabolicIndCompIso.{u, max v v', max v v', w} A
    (blockTriangularGroup_le_of_lt_imp_lt h)
    (unitriangularSubgroup_le_blockTriangularGroup _)
    ((unitriangularSubgroup_le_blockTriangularGroup _).trans
      (blockTriangularGroup_le_of_lt_imp_lt h))
    (continuousLeviProjection b F) isOpenQuotientMap_continuousLeviProjection
    (fun p ↦ (continuousLeviProjection_eq_one_iff p).symm)
    (fun p ↦ by rw [continuousLeviProjection_apply, Subgroup.mem_subgroupOf,
      leviProjection_mem_unitriangularSubgroup_iff h])
    (leviProjectionRestrict F h)
    (fun p ↦ by rw [continuousLeviProjection_apply, coe_leviProjectionRestrict])
    (fun p hp ↦ by rwa [continuousLeviProjection_apply, Subgroup.mem_subgroupOf,
      leviProjection_mem_blockTriangularGroup_iff h] at hp)
    (leviSubgroupLeviProjection F b' b)
    (fun p ↦ by rw [continuousLeviProjection_apply,
      leviSubgroupLeviProjection_leviProjectionRestrict]) _ _ _ _ _ _ _ r

/-- The transitivity isomorphism for `GL m F` sends `f` to `g ↦ f(g)(1)`. -/
theorem normalizedParabolicIndGLCompIso_hom_app_hom_hom_apply_val_val
    (W : SmoothRep.{max v v' w} A (leviSubgroup b' F))
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj
      ((normalizedParabolicIndLevi.{u, v, v', w} A h r).obj W)).obj) (g : GL m F) :
    (((normalizedParabolicIndGLCompIso.{u, v, v', w} A r h).hom.app W).hom.hom f).val.val g =
      (f.val.val g).val.val 1 :=
  normalizedParabolicIndCompIso_hom_app_hom_hom_apply_val_val.{u, max v v', max v v', w} _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ r W f g

/-- The inverse of the transitivity isomorphism for `GL m F` sends `f` to the function whose value
at `g` is `φ p ↦ δ_P^{-1/2}(p) f (p * g)`. -/
theorem normalizedParabolicIndGLCompIso_inv_app_hom_hom_apply_val_val_val_val
    (W : SmoothRep.{max v v' w} A (leviSubgroup b' F))
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b' r).obj W).obj) (g : GL m F)
    (p : blockTriangularGroup F b) :
    ((((normalizedParabolicIndGLCompIso.{u, v, v', w} A r h).inv.app W).hom.hom f).val.val
      g).val.val (leviProjection b F p) = (blockModulusChar F b r p)⁻¹ • f.val.val (p * g) := by
  rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply]
  exact normalizedParabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val.{u, max v v', max v v',
    w} _ _ _ (continuousLeviProjection b F) _ _ _ (leviProjectionRestrict F h) _ _
    (leviSubgroupLeviProjection F b' b) _ _ _
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b') _ _ _
    (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) r W f g p

end Transitivity

end TauCeti.SmoothRep
