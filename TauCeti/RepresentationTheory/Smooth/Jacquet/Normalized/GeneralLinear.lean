/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
import TauCeti.Algebra.Group.Subgroup.SubgroupOf
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# The normalized Jacquet functor for the standard parabolic subgroups of `GL m F`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring with a chosen unit `r` such that `r² = q`. A ranking `b` of the index type `m`
defines the standard parabolic subgroup `P = M ⋉ N` of `GL m F` of block upper triangular matrices,
with Levi factor the block diagonal matrices `M`. This file specializes the normalized Jacquet
functor `V ↦ δ_P^{-1/2} ⊗ V_N` to `P`, as a functor from smooth representations of `GL m F` to
smooth representations of `M`. It proves that this functor is left adjoint to normalized parabolic
induction, that it is transitive, and that it is exact if `q` is a unit in `A`.

## Main definitions

* `TauCeti.SmoothRep.resBlockTriangular A b`: restriction to a standard parabolic subgroup.
* `TauCeti.SmoothRep.normalizedJacquetFunctorGL A b r`: the normalized Jacquet functor from
  `GL m F` to the Levi subgroup of `b`.
* `TauCeti.SmoothRep.normalizedJacquetFunctorLevi A h r`: for a ranking `b'` finer than `b`, the
  normalized Jacquet functor from the Levi subgroup of `b` to that of `b'`.
* `TauCeti.SmoothRep.normalizedJacquetAdjunctionGL`: normalized Frobenius reciprocity.
* `TauCeti.SmoothRep.normalizedJacquetFunctorGLTransIso`: transitivity.

## Main results

* `TauCeti.SmoothRep.preservesHomology_normalizedJacquetFunctor_blockTriangularGroup`,
  `TauCeti.SmoothRep.preservesHomology_normalizedJacquetFunctorGL`: if `q` is a unit in `A`, then
  the normalized Jacquet functor is exact, on smooth representations of `P` and of `GL m F`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2 and Theorem 3.2.4.
-/

public section

open CategoryTheory Matrix Representation ValuativeRel
open TauCeti.ContinuousMonoidHom (subgroupInclusion subgroupSubtype)

namespace TauCeti.SmoothRep

universe u v v' w

variable (A : Type u) [CommRing A] {m : Type v'} [Fintype m] [DecidableEq m] {α β : Type*}
  [LinearOrder α] [LinearOrder β] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Restriction of smooth representations of `GL m F` to the standard parabolic subgroup of block
upper triangular matrices for the ranking `b`. -/
noncomputable abbrev resBlockTriangular (b : m → α) :
    SmoothRep.{w} A (GL m F) ⥤ SmoothRep.{w} A (blockTriangularGroup F b) :=
  resFunctor A ⟨(blockTriangularGroup F b).subtype, continuous_subtypeVal⟩

/-- **The normalized Jacquet functor for `GL m F`** and the standard parabolic subgroup of block
upper triangular matrices for the ranking `b`: it sends a smooth representation `V` of `GL m F` to
the coinvariants of the block upper unitriangular matrices, a representation of the block diagonal
matrices, twisted by the inverse of the square root of the modulus character. Here `r` is a unit of
`A` with `r² = q`, for the order `q` of the residue field of `F`. -/
noncomputable abbrev normalizedJacquetFunctorGL (b : m → α) (r : Aˣ) :
    SmoothRep.{w} A (GL m F) ⥤ SmoothRep.{w} A (leviSubgroup b F) :=
  resBlockTriangular A b ⋙
    normalizedJacquetFunctor A (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
      (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r

/-- **The normalized Jacquet functor between standard Levi subgroups of `GL m F`.** Let `b'` be a
ranking finer than `b`, and let `M` be the Levi subgroup of `b`. The block upper triangular matrices
for `b'` in `M` form a parabolic subgroup of `M`, whose Levi subgroup is that of `b'`. This is the
normalized Jacquet functor for this parabolic subgroup. -/
noncomputable abbrev normalizedJacquetFunctorLevi {b : m → α} {b' : m → β}
    (h : ∀ i j, b i < b j → b' i < b' j) (r : Aˣ) :
    SmoothRep.{w} A (leviSubgroup b F) ⥤ SmoothRep.{w} A (leviSubgroup b' F) :=
  resFunctor A (subgroupSubtype ((blockTriangularGroup F b').subgroupOf (leviSubgroup b F))) ⋙
    normalizedJacquetFunctor A (leviSubgroupLeviInclusion F h)
      (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) r

variable {A} {b : m → α} (r : Aˣ)

/-- A block diagonal matrix `g` acts on the normalized Jacquet module by `δ_P^{-1/2}(g)` times its
action on representatives. -/
theorem normalizedJacquetFunctorGL_obj_obj_ρ_apply_mk (V : SmoothRep.{w} A (GL m F))
    (g : leviSubgroup b F) (v : V.obj) :
    ((normalizedJacquetFunctorGL A b r).obj V).obj.ρ g
        (Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
            ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype) v) =
      (blockModulusChar F b r
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g))⁻¹ •
        Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
            ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype)
              (V.obj.ρ g v) := by
  rw [Units.blockModulusChar_def]
  exact normalizedJacquetFunctor_obj_obj_ρ_apply_mk
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    ((resBlockTriangular A b).obj V) g v

/-- **The normalized Jacquet functor of a standard parabolic subgroup of `GL m F` is exact** on the
smooth representations of the parabolic subgroup, if the order `q` of the residue field of `F` is a
unit in `A`: it preserves homology. The unit `r` in the normalization is arbitrary. -/
theorem preservesHomology_normalizedJacquetFunctor_blockTriangularGroup
    (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    (normalizedJacquetFunctor.{u, max v v', max v v', w} A
      (subgroupInclusion leviSubgroup_le_blockTriangularGroup :
        leviSubgroup b F →ₜ* blockTriangularGroup F b)
      (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r).PreservesHomology := by
  obtain ⟨K, hK, hN, h⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (A := A) b (FiniteField.isUnit_natCast_natCard_iff.1 hq)
  have hle (i) : K i ≤ blockTriangularGroup F b :=
    (le_iSup K i).trans (hN.ge.trans (unitriangularSubgroup_le_blockTriangularGroup b))
  have (i : ℕ) : CompactSpace ((K i).subgroupOf (blockTriangularGroup F b)) :=
    have := isCompact_iff_compactSpace.1 (h i).2.1
    (Subgroup.subgroupOfContinuousMulEquivOfLe (hle i)).symm.toHomeomorph.compactSpace
  exact preservesHomology_normalizedJacquetFunctor_of_hasUnitProOrder _ _ _ _ _
    (K := fun i ↦ (K i).subgroupOf (blockTriangularGroup F b))
    (Monotone.directed_le fun i j hij ↦ Subgroup.subgroupOf_mono _ (hK hij))
    ((congrArg (Subgroup.subgroupOf · _) hN).trans (Subgroup.subgroupOf_iSup hle))
    fun i ↦ (Subgroup.hasUnitProOrder_subgroupOf_iff (hle i)).2 (h i).2.2

/-- **The normalized Jacquet functor for `GL m F` is exact** if the order `q` of the residue field
of `F` is a unit in `A`: it preserves homology. The unit `r` in the normalization is arbitrary. -/
theorem preservesHomology_normalizedJacquetFunctorGL (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    (normalizedJacquetFunctorGL.{u, v, v', w} A (F := F) b r).PreservesHomology :=
  have := preservesHomology_normalizedJacquetFunctor_blockTriangularGroup.{u, v, v', w}
    (b := b) r hq
  Functor.preservesHomology_comp (resBlockTriangular A b) _

variable (A b) in
/-- **Normalized Frobenius reciprocity for `GL m F`**: the normalized Jacquet functor of the
standard parabolic subgroup of `b` is left adjoint to normalized parabolic induction, over every
commutative ring of coefficients with a chosen square root `r` of `q`. -/
noncomputable def normalizedJacquetAdjunctionGL :
    normalizedJacquetFunctorGL.{u, v, v', max v v' w} A (F := F) b r ⊣
      normalizedParabolicIndGL.{u, v, v', w} A b r :=
  normalizedJacquetAdjunction.{u, max v v', max v v', w} A (continuousLeviProjection b F)
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
    (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection]) _
    (fun _ hp ↦ conjModulus_unitriangularSubgroup_eq_one_of_mem hp) _ _ r

variable (A b) in
/-- Normalized Frobenius reciprocity for `GL m F` is `normalizedJacquetAdjunction` for the standard
parabolic subgroup of `b`, the Levi projection and the inclusion of the Levi subgroup. -/
theorem normalizedJacquetAdjunctionGL_def :
    normalizedJacquetAdjunctionGL.{u, v, v', w} A (F := F) b r =
      normalizedJacquetAdjunction.{u, max v v', max v v', w} A (continuousLeviProjection b F)
        (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
        (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
        (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection])
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
        (fun _ hp ↦ conjModulus_unitriangularSubgroup_eq_one_of_mem hp)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r :=
  (rfl)

/-- Normalized Frobenius reciprocity for `GL m F` sends `f` to `v ↦ (g ↦ f [g v])`. -/
theorem normalizedJacquetAdjunctionGL_homEquiv_apply_hom_hom_apply_val_val
    {V : SmoothRep.{max v v' w} A (GL m F)} {W : SmoothRep.{max v v' w} A (leviSubgroup b F)}
    (f : (normalizedJacquetFunctorGL.{u, v, v', max v v' w} A b r).obj V ⟶ W) (v : V.obj)
    (g : GL m F) :
    (((normalizedJacquetAdjunctionGL.{u, v, v', w} A b r).homEquiv V W f).hom.hom v).val.val g =
      f.hom.hom (Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
          ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype)
            (V.obj.ρ g v)) :=
  normalizedJacquetAdjunction_homEquiv_apply_hom_hom_apply_val_val.{u, max v v', max v v', w} _ _ _
    _ _ _ _ _ r f v g

/-- The inverse of normalized Frobenius reciprocity for `GL m F` sends `f` to `[v] ↦ f(v)(1)`. -/
theorem normalizedJacquetAdjunctionGL_homEquiv_symm_apply_hom_hom_apply_mk
    {V : SmoothRep.{max v v' w} A (GL m F)} {W : SmoothRep.{max v v' w} A (leviSubgroup b F)}
    (f : V ⟶ (normalizedParabolicIndGL.{u, v, v', w} A b r).obj W) (v : V.obj) :
    (((normalizedJacquetAdjunctionGL.{u, v, v', w} A b r).homEquiv V W).symm f).hom.hom
        (Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
            ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype) v) =
      (f.hom.hom v).val.val 1 :=
  normalizedJacquetAdjunction_homEquiv_symm_apply_hom_hom_apply_mk.{u, max v v', max v v', w} _ _ _
    _ _ _ _ _ r f v

/-- The counit of normalized Frobenius reciprocity for `GL m F` is evaluation at `1`: it sends the
class of `f ∈ i_P^G(W)` to `f 1`. -/
theorem normalizedJacquetAdjunctionGL_counit_app_hom_hom_apply_mk
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    (f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj) :
    ((normalizedJacquetAdjunctionGL.{u, v, v', w} A b r).counit.app W).hom.hom
        (Coinvariants.mk (((resBlockTriangular A b).obj
          ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W)).obj.ρ.comp
            ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype) f) =
      f.val.val 1 := by
  rw [normalizedJacquetAdjunctionGL_def.{u, v, v', w}]
  exact normalizedJacquetAdjunction_counit_app_hom_hom_apply_mk.{u, max v v', max v v', w} _ _ _ _ _
    _ _ _ r W f

section Transitivity

variable {b' : m → β} (h : ∀ i j, b i < b j → b' i < b' j)

variable (A) in
/-- Transitivity on smooth representations of the parabolic subgroup of `b`, before the restriction
from `GL m F` to it. -/
private noncomputable def blockJacquetTransIso :
    normalizedJacquetFunctor.{u, max v v', max v v', w} A
        (subgroupInclusion leviSubgroup_le_blockTriangularGroup :
          leviSubgroup b F →ₜ* blockTriangularGroup F b)
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r ⋙
          normalizedJacquetFunctorLevi A h r ≅
      resFunctor A (subgroupInclusion (blockTriangularGroup_le_of_lt_imp_lt h)) ⋙
        normalizedJacquetFunctor A
          (subgroupInclusion leviSubgroup_le_blockTriangularGroup :
          leviSubgroup b' F →ₜ* blockTriangularGroup F b')
          (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b')
          (one_lt_natCard_residueField (K := F) (R := ℕ))
          (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r :=
  normalizedJacquetFunctorTransIso A
    (N := unitriangularSubgroup b F) (N' := unitriangularSubgroup b' F)
    (R := (blockTriangularGroup F b').subgroupOf (leviSubgroup b F))
    (S := (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F))
    (blockTriangularGroup_le_of_lt_imp_lt h) (unitriangularSubgroup_le_blockTriangularGroup b)
    (unitriangularSubgroup_le_blockTriangularGroup b')
    (fun _ hx ↦ unitriangularSubgroup_le_blockTriangularGroup b' hx) (continuousLeviProjection b F)
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
    (fun p ↦ (continuousLeviProjection_eq_one_iff p).symm)
    (fun p ↦ by rw [continuousLeviProjection_apply, Subgroup.mem_subgroupOf,
      leviProjection_mem_unitriangularSubgroup_iff h])
    (leviSubgroupLeviInclusion F h) (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun g ↦ (coe_leviSubgroupLeviInclusion h g).symm)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b')
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
    (fun _ hs ↦ conjModulus_unitriangularSubgroup_eq_one_of_mem (b' := b') hs)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩)
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩)
    (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) r

variable (A) in
/-- Restriction in stages, from `GL m F` to the parabolic subgroups of `b` and `b'`. -/
private noncomputable def resBlockTriangularCompIso :
    resBlockTriangular.{u, v, v', w} A (F := F) b ⋙
        resFunctor A (subgroupInclusion (blockTriangularGroup_le_of_lt_imp_lt h)) ≅
      resBlockTriangular A b' :=
  resFunctorCompIso A _ _

variable (A) in
/-- **Transitivity of the normalized Jacquet functor for `GL m F`.** Let `b'` be a ranking finer
than `b`. The normalized Jacquet functor from `GL m F` to the Levi subgroup of `b`, followed by that
to the Levi subgroup of `b'`, is the normalized Jacquet functor from `GL m F` to the Levi subgroup
of `b'`. The three functors use the same square root `r` of `q`. -/
noncomputable def normalizedJacquetFunctorGLTransIso :
    normalizedJacquetFunctorGL.{u, v, v', w} A (F := F) b r ⋙ normalizedJacquetFunctorLevi A h r ≅
      normalizedJacquetFunctorGL A b' r :=
  Functor.isoWhiskerLeft (resBlockTriangular A b)
    (blockJacquetTransIso.{u, v, v', w} A r h) ≪≫
    Functor.isoWhiskerRight
      (resBlockTriangularCompIso A h)
      (normalizedJacquetFunctor A (subgroupInclusion leviSubgroup_le_blockTriangularGroup) _ _ _ r)

/-- The transitivity isomorphism of the normalized Jacquet functor for `GL m F` sends `[[v]]` to
`[v]`. -/
theorem normalizedJacquetFunctorGLTransIso_hom_app_hom_hom_apply_mk_mk
    (V : SmoothRep.{w} A (GL m F)) (v : V.obj) :
    ((normalizedJacquetFunctorGLTransIso A r h).hom.app V).hom.hom
        (Coinvariants.mk (((normalizedJacquetFunctorGL.{u, v, v', w} A b r ⋙
          resFunctor A (subgroupSubtype
            ((blockTriangularGroup F b').subgroupOf (leviSubgroup b F)))).obj V).obj.ρ.comp
            (((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).subgroupOf
              ((blockTriangularGroup F b').subgroupOf (leviSubgroup b F))).subtype)
          (Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
              ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype) v)) =
      Coinvariants.mk (((resBlockTriangular A b').obj V).obj.ρ.comp
          ((unitriangularSubgroup b' F).subgroupOf (blockTriangularGroup F b')).subtype) v := by
  -- The first factor sends `[[v]]` to `[v]`, and the second is an identity on `V`.
  have h₁ : ((blockJacquetTransIso A r h).hom.app ((resBlockTriangular A b).obj V)).hom.hom _ = _ :=
    normalizedJacquetFunctorTransIso_hom_app_hom_hom_apply_mk_mk A _ _ _ _
      (continuousLeviProjection b F) (subgroupInclusion leviSubgroup_le_blockTriangularGroup) _ _ _
      (leviSubgroupLeviInclusion F h) (subgroupInclusion leviSubgroup_le_blockTriangularGroup) _ _ _
      (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b') _ _ _ _
      (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) r _ v
  have h₂ := normalizedJacquetFunctor_map_hom_hom_apply_mk
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b')
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    ((resBlockTriangularCompIso A h).hom.app V) v
  exact (congrArg ((normalizedJacquetFunctor A
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup) _ _ _ r).map
      ((resBlockTriangularCompIso A h).hom.app V)).hom.hom h₁).trans h₂

/-- The inverse of the transitivity isomorphism of the normalized Jacquet functor for `GL m F` sends
`[v]` to `[[v]]`. -/
theorem normalizedJacquetFunctorGLTransIso_inv_app_hom_hom_apply_mk
    (V : SmoothRep.{w} A (GL m F)) (v : V.obj) :
    ((normalizedJacquetFunctorGLTransIso A r h).inv.app V).hom.hom
        (Coinvariants.mk (((resBlockTriangular A b').obj V).obj.ρ.comp
          ((unitriangularSubgroup b' F).subgroupOf (blockTriangularGroup F b')).subtype) v) =
      Coinvariants.mk (((normalizedJacquetFunctorGL.{u, v, v', w} A b r ⋙
          resFunctor A (subgroupSubtype
            ((blockTriangularGroup F b').subgroupOf (leviSubgroup b F)))).obj V).obj.ρ.comp
            (((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).subgroupOf
              ((blockTriangularGroup F b').subgroupOf (leviSubgroup b F))).subtype)
          (Coinvariants.mk (((resBlockTriangular A b).obj V).obj.ρ.comp
              ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)).subtype) v) :=
  let I := normalizedJacquetFunctorGLTransIso.{u, v, v', w} A r h
  (congrArg (I.inv.app V).hom.hom
    (normalizedJacquetFunctorGLTransIso_hom_app_hom_hom_apply_mk_mk r h V v)).symm.trans
      (congrArg (fun ξ ↦ ξ.hom.hom (Coinvariants.mk _ (Coinvariants.mk _ v)))
        (I.hom_inv_id_app V))

end Transitivity

end TauCeti.SmoothRep
