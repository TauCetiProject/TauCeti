/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Slice.Iterated
public import TauCeti.Topology.Algebra.Module.Equiv.Finset.Sdiff
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.OrientationLine

/-!
# The cocycle condition for the coordinate changes of orientation lines

Let `𝒜` be an implicit atlas and let `I ⊆ J` be finite sets of indices. At a point `x ∈ Z_IJ` over
the regular locus of `X_I`, the coordinate change of a class `o` of
`H_r(E_(J ∖ I), E_(J ∖ I) ∖ 0; ℤ)` is the map `c ↦ o × c` from the local homology of `X_I` at
`ψ_IJ x` to that of `X_J` at `x` (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange`). For
orientations `o` these maps are the ingredients of the transitions between the orientation lines
from which the virtual orientation sheaf `o_X` is glued (Pardon, Definition 4.1.3): the transitions
combine them with the dual lines `o(E_I)^∨` so that `o` cancels
(`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transition`). This file proves the **cocycle
condition** of the coordinate changes (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_comp`):
for `I ⊆ J ⊆ K` and `x ∈ Z_IK`, the coordinate change from `X_I` to `X_J` at `ψ_JK x` with class
`o`, followed by the one from `X_J` to `X_K` at `x` with class `o'`, is the one from `X_I` to `X_K`
at `x` with class `o' × o`.

* **Normal classes.** The class `o' × o` lives in the local homology of
  `E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` (`ContinuousLinearEquiv.piFinsetSdiff`); it is
  `TauCeti.localHomologySdiffCross`. It is linear in each factor
  (`TauCeti.localHomologySdiffCross_add_left`, `TauCeti.localHomologySdiffCross_zsmul_right`, and
  their siblings). If `o'` and `o` are orientations, so is `o' × o`
  (`TauCeti.IsLocalOrientation.localHomologySdiffCross`). The product `o ↦ o' × o` with an
  orientation `o'` is an isomorphism (`TauCeti.localHomologySdiffCrossEquiv`). For
  `I ⊆ J ⊆ K ⊆ L` the product is associative, `o'' × (o' × o) = (o'' × o') × o`, up to the degree
  identification `t + (s + r) = t + s + r` (`TauCeti.localHomologySdiffCross_assoc`), and it
  commutes with identifications of the degrees of its factors
  (`TauCeti.localHomologySdiffCross_eqToHom_left`, `TauCeti.localHomologySdiffCross_eqToHom_right`).
* **Geometry.** By the cocycle condition of the footprint maps, `ψ_JK` restricts to a map
  `Z_IK → Z_IJ` near `x`, through which `s_(J ∖ I)` on `X_J` becomes the `E_(J ∖ I)` component of
  `s_(K ∖ I)` on `X_K` (`TauCeti.ImplicitAtlas.Core.kuranishiSdiff_footprintMap`). So the cross
  product with `o` in `X_J` can be computed in `Z_JK`
  (`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologyIso_hom`).
* **Associativity of the slice crosses.** Crossing with `o` in `Z_JK` and with `o'` in `X_K` is
  crossing with `o' × o`
  (`OpenPartialHomeomorph.localHomologySliceCross_comp_localHomologySliceCross`). This is distinct
  from the associativity of the product of normal classes above.

The base points `ψ_IJ (ψ_JK x)` and `ψ_IK x`, and the degrees `s + (r + k)` and `(s + r) + k`, are
equal but not definitionally so; the statement compares them by `eqToHom`. The local constancy of
the coordinate changes is in `TauCeti.Topology.ImplicitAtlas.LocallyOrientable.LocallyConstant`, and
the sheaf `o_X` is constructed in `TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Basic`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Definition 4.1.3 (the virtual orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Module

namespace TauCeti

section Sdiff

variable {A : Type} [DecidableEq A] {E : A → Type} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] {I J K : Finset A}

/-- **The product of normal classes.** For `I ⊆ J ⊆ K`, the class `o' × o` of `E_(K ∖ I)` at `0`,
where `o'` is a class of `E_(K ∖ J)` and `o` is a class of `E_(J ∖ I)`: their local cross product,
read through the identification `E_(K ∖ J) × E_(J ∖ I) ≃ E_(K ∖ I)`. -/
def localHomologySdiffCross (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ I)) → E α)) (s + r) :=
  localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK).toHomeomorph.toContinuousMap
    (Homeomorph.preimage_singleton_subset_of_apply_eq
      (map_zero (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK))) (s + r)
    (localHomologyCrossLeft 0 o' r 0 o)

/-- The class `o' × o` of `E_(K ∖ I)` is the image of the local cross product of `o'` and `o` under
the identification `E_(K ∖ J) × E_(J ∖ I) ≃ E_(K ∖ I)`. -/
theorem localHomologySdiffCross_def (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK o' o =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK).toHomeomorph.toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          (map_zero (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK))) (s + r)
        (localHomologyCrossLeft 0 o' r 0 o) :=
  (rfl)

/-- The identification `E_(K ∖ J) × E_(J ∖ I) ≃ E_(K ∖ I)` induces an isomorphism of the local
homology at `0`, in every degree. -/
private theorem isIso_localHomologyMap_piFinsetSdiff (hIJ : I ⊆ J) (hJK : J ⊆ K) (k : ℕ) :
    IsIso (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK).toHomeomorph.toContinuousMap
      (Homeomorph.preimage_singleton_subset_of_apply_eq
        (map_zero (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK))) k) :=
  isIso_localHomologyMap_homeomorph _ _ _ (Homeomorph.preimage_singleton_subset_of_apply_eq
    (map_zero (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK).symm)) k

/-- The product with a local orientation `o'` of `E_(K ∖ J)` is a bijection `o ↦ o' × o` from the
local homology of `E_(J ∖ I)` at `0` to that of `E_(K ∖ I)`, in every degree. -/
theorem IsLocalOrientation.bijective_localHomologySdiffCross [∀ α, FiniteDimensional ℝ (E α)]
    (hIJ : I ⊆ J) (hJK : J ⊆ K) {s : ℕ} (hs : finrank ℝ ((α : ↥(K \ J)) → E α) = s)
    {o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s} (ho' : IsLocalOrientation 0 s o') (r : ℕ) :
    Function.Bijective (TauCeti.localHomologySdiffCross (r := r) hIJ hJK o') := by
  have := isIso_localHomologyMap_piFinsetSdiff (E := E) hIJ hJK (s + r)
  rw [funext (TauCeti.localHomologySdiffCross_def hIJ hJK o')]
  exact (ConcreteCategory.bijective_of_isIso _).comp (bijective_localHomologyCrossLeft 0 hs ho'
      (OpenPartialHomeomorph.refl ((α : ↥(J \ I)) → E α)) (by simp) r)

/-- For `I ⊆ J ⊆ K` and a local orientation `o'` of `E_(K ∖ J)`, the isomorphism `o ↦ o' × o` from
the local homology of `E_(J ∖ I)` at `0` in degree `r` to that of `E_(K ∖ I)` in degree
`k = s + r`. -/
def localHomologySdiffCrossEquiv [∀ α, FiniteDimensional ℝ (E α)] (hIJ : I ⊆ J) (hJK : J ⊆ K)
    {s : ℕ} (hs : finrank ℝ ((α : ↥(K \ J)) → E α) = s)
    (o' : LocalOrientation ((α : ↥(K \ J)) → E α) 0 s) {r k : ℕ} (hk : s + r = k) :
    (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(J \ I)) → E α)) r :
        ModuleCat.{0} ℤ) ≃+
      (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(K \ I)) → E α)) k :
        ModuleCat.{0} ℤ) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun o ↦ eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(K \ I)) → E α))) hk) (localHomologySdiffCross hIJ hJK o'.val o))
      fun o₁ o₂ ↦ by simp only [localHomologySdiffCross_def, map_add])
    ((ConcreteCategory.bijective_of_isIso (eqToHom (congrArg (localHomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(K \ I)) → E α))) hk))).comp
      (o'.property.bijective_localHomologySdiffCross hIJ hJK hs r))

/-- `TauCeti.localHomologySdiffCrossEquiv` is the product of normal classes with `o'`. -/
@[simp]
theorem localHomologySdiffCrossEquiv_apply [∀ α, FiniteDimensional ℝ (E α)] (hIJ : I ⊆ J)
    (hJK : J ⊆ K) {s : ℕ} (hs : finrank ℝ ((α : ↥(K \ J)) → E α) = s)
    (o' : LocalOrientation ((α : ↥(K \ J)) → E α) 0 s) {r k : ℕ} (hk : s + r = k)
    (o : (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(J \ I)) → E α)) r :
        ModuleCat.{0} ℤ)) :
    localHomologySdiffCrossEquiv hIJ hJK hs o' hk o =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(K \ I)) → E α))) hk) (localHomologySdiffCross hIJ hJK o'.val o) :=
  (rfl)

/-- The product of normal classes is additive in its first factor. -/
@[simp]
theorem localHomologySdiffCross_add_left (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o'₁ o'₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK (o'₁ + o'₂) o =
      localHomologySdiffCross hIJ hJK o'₁ o + localHomologySdiffCross hIJ hJK o'₂ o := by
  simp only [localHomologySdiffCross_def, localHomologyCrossLeft_add, ModuleCat.hom_add,
    LinearMap.add_apply, map_add]

/-- The product of normal classes is additive in its second factor. -/
@[simp]
theorem localHomologySdiffCross_add_right (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o₁ o₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK o' (o₁ + o₂) =
      localHomologySdiffCross hIJ hJK o' o₁ + localHomologySdiffCross hIJ hJK o' o₂ := by
  simp only [localHomologySdiffCross_def, map_add]

/-- The product of normal classes is linear in its first factor. -/
@[simp]
theorem localHomologySdiffCross_zsmul_left (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ} (c : ℤ)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK (c • o') o = c • localHomologySdiffCross hIJ hJK o' o := by
  simp only [localHomologySdiffCross_def, localHomologyCrossLeft_zsmul, ModuleCat.hom_smul,
    LinearMap.smul_apply, LinearMap.map_smul_of_tower]

/-- The product of normal classes is linear in its second factor. -/
@[simp]
theorem localHomologySdiffCross_zsmul_right (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ} (c : ℤ)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK o' (c • o) = c • localHomologySdiffCross hIJ hJK o' o := by
  simp only [localHomologySdiffCross_def, map_zsmul]

/-- The product of normal classes vanishes when its first factor does. -/
@[simp]
theorem localHomologySdiffCross_zero_left (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK
      (0 : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(K \ J)) → E α)) s) o = 0 := by
  simpa using localHomologySdiffCross_zsmul_left hIJ hJK (s := s) 0 0 o

/-- The product of normal classes vanishes when its second factor does. -/
@[simp]
theorem localHomologySdiffCross_zero_right (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s) :
    localHomologySdiffCross hIJ hJK o'
      (0 : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(J \ I)) → E α)) r) = 0 := by
  simp only [localHomologySdiffCross_def, map_zero]

/-- Reversing the first factor reverses the product of normal classes. -/
@[simp]
theorem localHomologySdiffCross_neg_left (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK (-o') o = -localHomologySdiffCross hIJ hJK o' o := by
  simpa using localHomologySdiffCross_zsmul_left hIJ hJK (-1) o' o

/-- Reversing the second factor reverses the product of normal classes. -/
@[simp]
theorem localHomologySdiffCross_neg_right (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK o' (-o) = -localHomologySdiffCross hIJ hJK o' o := by
  simpa using localHomologySdiffCross_zsmul_right hIJ hJK (-1) o' o

/-- The product of normal classes commutes with identifications of the degree of the first
factor. -/
theorem localHomologySdiffCross_eqToHom_left (hIJ : I ⊆ J) (hJK : J ⊆ K) {s s' r : ℕ} (e : s = s')
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK
        (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _) e) o') o =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _) (congrArg (· + r) e))
        (localHomologySdiffCross hIJ hJK o' o) := by
  subst e
  rfl

/-- The product of normal classes commutes with identifications of the degree of the second
factor. -/
theorem localHomologySdiffCross_eqToHom_right (hIJ : I ⊆ J) (hJK : J ⊆ K) {s r r' : ℕ}
    (e : r = r')
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross hIJ hJK o'
        (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _) e) o) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _) (congrArg (s + ·) e))
        (localHomologySdiffCross hIJ hJK o' o) := by
  subst e
  rfl

/-- The product of local orientations is a local orientation. -/
theorem IsLocalOrientation.localHomologySdiffCross [∀ α, FiniteDimensional ℝ (E α)] (hIJ : I ⊆ J)
    (hJK : J ⊆ K) {s r : ℕ} (hs : finrank ℝ ((α : ↥(K \ J)) → E α) = s)
    {o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s} (ho' : IsLocalOrientation 0 s o')
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r} (ho : IsLocalOrientation 0 r o) :
    IsLocalOrientation 0 (s + r) (TauCeti.localHomologySdiffCross hIJ hJK o' o) := by
  have h := ho'.localHomologyCross hs ho
  rw [← localHomologyCrossLeft_apply] at h
  have := isIso_localHomologyMap_piFinsetSdiff (E := E) hIJ hJK (s + r)
  rw [localHomologySdiffCross_def]
  exact h.map (asIso (localHomologyMap _ _ _ (s + r)))

/-- **Associativity of the product of normal classes.** For `I ⊆ J ⊆ K ⊆ L` and classes `o''`,
`o'` and `o` of `E_(L ∖ K)`, `E_(K ∖ J)` and `E_(J ∖ I)` at `0`, the classes `o'' × (o' × o)` and
`(o'' × o') × o` of `E_(L ∖ I)` agree. Their degrees `t + (s + r)` and `t + s + r` are equal but
not definitionally so, and an `eqToHom` compares them. -/
theorem localHomologySdiffCross_assoc {L : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K) (hKL : K ⊆ L)
    {t s r : ℕ}
    (o'' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(L \ K)) → E α)) t)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) :
    localHomologySdiffCross (hIJ.trans hJK) hKL o'' (localHomologySdiffCross hIJ hJK o' o) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
          ({0} : Set ((α : ↥(L \ I)) → E α))) (Nat.add_assoc t s r))
        (localHomologySdiffCross hIJ (hJK.trans hKL) (localHomologySdiffCross hJK hKL o'' o')
          o) := by
  set φ₁ := ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK
  set φ₃ := ContinuousLinearEquiv.piFinsetSdiff ℝ E hJK hKL
  have h₁ : φ₁.toHomeomorph.toContinuousMap ⁻¹' {0} ⊆ {(0, 0)} :=
    Homeomorph.preimage_singleton_subset_of_apply_eq (map_zero φ₁)
  have h₃ : φ₃.toHomeomorph.toContinuousMap ⁻¹' {0} ⊆ {(0, 0)} :=
    Homeomorph.preimage_singleton_subset_of_apply_eq (map_zero φ₃)
  have hid : ContinuousMap.id ((α : ↥(J \ I)) → E α) ⁻¹' {0} ⊆ {0} := subset_rfl
  -- Both sides are images of the class `w = (o'' × o') × o` of
  -- `(E_(L ∖ K) × E_(K ∖ J)) × E_(J ∖ I)`: the left side under `φ₂ ∘ (id × φ₁) ∘ assoc`, by the
  -- associativity of the local cross product, and the right side under `φ₄ ∘ (φ₃ × id)`.
  have hl₁ := ConcreteCategory.congr_hom
    (localHomologyCrossLeft_comp_localHomologyMap_prodMap_id (0 : (α : ↥(L \ K)) → E α)
      φ₁.toHomeomorph.toContinuousMap h₁ o'' (s + r)) (localHomologyCrossLeft 0 o' r 0 o)
  have hl₂ := ConcreteCategory.congr_hom
    (localHomologyCrossLeft_comp_localHomologyCrossLeft o'' o' r (0 : (α : ↥(J \ I)) → E α)) o
  have hr := ConcreteCategory.congr_hom
    (localHomologyCrossLeft_comp_localHomologyMap (0, 0) φ₃.toHomeomorph.toContinuousMap
      (ContinuousMap.id _) h₃ hid (localHomologyCrossLeft 0 o'' s 0 o') r) o
  simp only [ConcreteCategory.comp_apply, localHomologyMap_eq_id _ rfl hid,
    ConcreteCategory.id_apply] at hl₁ hl₂ hr
  rw [localHomologySdiffCross_def, localHomologySdiffCross_def, localHomologySdiffCross_def,
    localHomologySdiffCross_def, ← hl₁, hl₂, ← hr]
  generalize localHomologyCrossLeft (0, 0) (localHomologyCrossLeft 0 o'' s 0 o') r 0 o = w
  -- The maps of local homology commute with the identification of the degrees.
  have key {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (j : C(M, N)) {S : Set M}
      {T : Set N} (h : j ⁻¹' T ⊆ S) {n n' : ℕ} (e : n = n')
      (x : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j h n'
          (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) S) e) x) =
        eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) T) e)
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j h n x) :=
    (ConcreteCategory.congr_hom
      (eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j h n) e) x).symm
  -- `erw`: the base point `0` of a product, used by `localHomologySdiffCross`, and the pair
  -- `(0, 0)`, used by the cross products, agree only after unfolding the zero of the product.
  erw [key _ _ (Nat.add_assoc t s r), key _ _ (Nat.add_assoc t s r)]
  congr 1
  simp only [← ConcreteCategory.comp_apply]
  erw [localHomologyMap_comp, localHomologyMap_comp, localHomologyMap_comp]
  congr 3
  ext ⟨⟨a, b⟩, c⟩ : 1
  exact ContinuousLinearEquiv.piFinsetSdiff_assoc ℝ E hIJ hJK hKL a b c

end Sdiff

namespace ImplicitAtlas

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-- Reading a class of `Z_IK` in `X_I` through `ψ_IJ ∘ ψ_JK` is reading it through `ψ_IK`. -/
private theorem localHomologyIso_inv_comp_localHomologyMap_preimageVal {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (hDC : kuranishiZeroSet 𝒜.kuranishi I K ⊆ kuranishiZeroSet 𝒜.kuranishi J K)
    {x : (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K))}
    {y : kuranishiZeroSet 𝒜.kuranishi I J}
    {ψ : OpenPartialHomeomorph (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K)) (kuranishiZeroSet 𝒜.kuranishi I J)}
    (hxψ : x ∈ ψ.source) (hψx : ψ x = y)
    (hψ : ∀ z ∈ ψ.source, (ψ z : T J) = 𝒜.footprintMap hJK z)
    {Ψ₁ : OpenPartialHomeomorph (kuranishiZeroSet 𝒜.kuranishi I J) (T I)}
    {Ψ₂ : OpenPartialHomeomorph (kuranishiZeroSet 𝒜.kuranishi I K) (T I)}
    (hΨ₁ : 𝒜.footprintMap hIJ = Ψ₁) (hΨ₂ : 𝒜.footprintMap (hIJ.trans hJK) = Ψ₂)
    (hy : y ∈ Ψ₁.source) (hx : (⟨(x : kuranishiZeroSet 𝒜.kuranishi J K).val, x.property⟩ :
      kuranishiZeroSet 𝒜.kuranishi I K) ∈ Ψ₂.source) {z₁ z₂ : T I} (hz₁ : Ψ₁ y = z₁)
    (hz₂ : Ψ₂ ⟨(x : kuranishiZeroSet 𝒜.kuranishi J K).val, x.property⟩ = z₂) (hz : z₂ = z₁)
    (k : ℕ)
    (hi : (Homeomorph.Set.preimageVal hDC).toContinuousMap ⁻¹'
      {(⟨(x : kuranishiZeroSet 𝒜.kuranishi J K).val, x.property⟩ :
        kuranishiZeroSet 𝒜.kuranishi I K)} ⊆ {x})
    (h : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {z₁} k =
      localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {z₂} k) :
    (Ψ₁.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hy hz₁ k).inv ≫
        (ψ.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hxψ hψx k).inv ≫
          localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
            (Homeomorph.Set.preimageVal hDC).toContinuousMap hi k =
      eqToHom h ≫ (Ψ₂.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hx hz₂ k).inv := by
  subst hz
  let i := (Homeomorph.Set.preimageVal hDC).toOpenPartialHomeomorph
  have hxi : x ∈ i.source := by simp [i]
  have hiz (z) : i z = ⟨(z : kuranishiZeroSet 𝒜.kuranishi J K).val, z.property⟩ := by simp [i]
  rw [eqToHom_refl, Category.id_comp, Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc,
    Iso.eq_comp_inv, ← i.localHomologyIso_hom_eq_localHomologyMap _ hxi
      (hiz x) (Filter.Eventually.of_forall fun _ ↦ by simp [i]) hi k,
    ← Iso.trans_hom, ← Iso.trans_hom, ← OpenPartialHomeomorph.localHomologyIso_trans,
    ← OpenPartialHomeomorph.localHomologyIso_trans]
  refine congrArg Iso.hom (OpenPartialHomeomorph.localHomologyIso_congr _ ?_ _ _ _ _)
  filter_upwards [ψ.open_source.mem_nhds hxψ] with z hz
  have hψz : ψ z = ⟨𝒜.footprintMap hJK z,
      (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK z).1 z.property⟩ :=
    Subtype.ext (hψ z hz)
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, ← hΨ₁, ← hΨ₂, hψz,
    hiz, 𝒜.footprintMap_footprintMap_mk hIJ hJK z z.property]

/-- Let `Ψ` be `ψ_JK` near a point `x` of `Z_IK ⊆ Z_JK`. Crossing with a normal class `o` of `X_I`
in `X_J`, going back to `Z_JK` through `Ψ`, and crossing with a normal class `o'` of `X_J` in `X_K`
is crossing with the class `o' × o`, once the initial class is read in `Z_IK` through `Ψ`. -/
private theorem localHomologySliceCross_comp_inv_comp_localHomologySliceCross {F F' F'' : Type}
    [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace F''] {I J K : Finset A}
    (hIJ : I ⊆ J) (hJK : J ⊆ K)
    [Nonempty (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K))] [Nonempty (kuranishiZeroSet 𝒜.kuranishi I J)]
    {x : (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K))} {y : kuranishiZeroSet 𝒜.kuranishi I J}
    {Ψ : OpenPartialHomeomorph (kuranishiZeroSet 𝒜.kuranishi J K) (T J)}
    (hΨ : 𝒜.footprintMap hJK = Ψ)
    (hD : Ψ.IsImage (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K)) (kuranishiZeroSet 𝒜.kuranishi I J))
    (hxΨ : (x : kuranishiZeroSet 𝒜.kuranishi J K) ∈ Ψ.source) (hΨx : Ψ x = y)
    {e₁ : OpenPartialHomeomorph (T J) (((α : ↥(J \ I)) → E α) × F)}
    {e₂ : OpenPartialHomeomorph (T K) (((α : ↥(K \ J)) → E α) × F')}
    {e : OpenPartialHomeomorph (T K) (((α : ↥(K \ I)) → E α) × F'')}
    (he₁ : ∀ z ∈ e₁.source, (e₁ z).1 = kuranishiSdiff 𝒜.kuranishi I J z)
    (he₂ : ∀ z ∈ e₂.source, (e₂ z).1 = kuranishiSdiff 𝒜.kuranishi J K z)
    (he : ∀ z ∈ e.source, (e z).1 = kuranishiSdiff 𝒜.kuranishi I K z)
    (hye₁ : (y : T J) ∈ e₁.source)
    (hxe₂ : ((x : kuranishiZeroSet 𝒜.kuranishi J K) : T K) ∈ e₂.source)
    (hxe : ((x : kuranishiZeroSet 𝒜.kuranishi J K) : T K) ∈ e.source) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    e₁.localHomologySliceCross (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he₁) hye₁ o k ≫
        (Ψ.localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hxΨ hΨx (r + k)).inv ≫
          e₂.localHomologySliceCross (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he₂) hxe₂ o'
            (r + k) =
      ((Ψ.subtypeMap hD).localHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((Ψ.subtypeMap_source hD).symm ▸ hxΨ)
          (Subtype.ext ((Ψ.coe_subtypeMap_apply hD hxΨ).trans hΨx)) k).inv ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Homeomorph.Set.preimageVal (kuranishiZeroSet_mono 𝒜.kuranishi hIJ K)).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (Homeomorph.Set.preimageVal_apply _ x))
          k ≫
        e.localHomologySliceCross (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he)
          (x := ⟨(x : kuranishiZeroSet 𝒜.kuranishi J K).val, x.property⟩) hxe
          (localHomologySdiffCross hIJ hJK o' o) k ≫
        eqToHom (by rw [Nat.add_assoc]) := by
  -- The chart of `Z_JK` at `x` which measures `s_(J ∖ I)`, read in `X_J` through `ψ_JK`.
  let e₁' := Ψ.trans e₁
  have he₁s (z) (hz : z ∈ e₁'.source) : z ∈ Ψ.source ∧ Ψ z ∈ e₁.source := by simpa [e₁'] using hz
  have hC₁ := 𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he₁
  have hC₁' := hD.mem_iff_fst_trans_eq_zero hC₁
  have hxe₁' : (x : kuranishiZeroSet 𝒜.kuranishi J K) ∈ e₁'.source :=
    OpenPartialHomeomorph.mem_trans_source_of_apply_eq hxΨ hΨx hye₁
  -- The slices in the charts `e₁'` and `e₂` compose to the slice in the chart `e`.
  have hslice := e.localHomologySliceCross_comp_localHomologySliceCross e₂
    (kuranishiZeroSet_mono 𝒜.kuranishi hIJ K) (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he₂)
    (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he) e₁' hC₁' hxe hxe₁' hxe₂
    (ContinuousLinearEquiv.piFinsetSdiff ℝ E hIJ hJK)
    (fun z hz hz' ↦ by
      rw [ContinuousLinearEquiv.piFinsetSdiff_symm_apply, he _ hz,
        ← 𝒜.kuranishiSdiff_footprintMap I hJK z, hΨ]
      exact he₁ _ (he₁s z hz').2)
    (fun z hz hz' ↦ by
      rw [ContinuousLinearEquiv.piFinsetSdiff_symm_apply, he _ hz, he₂ _ hz']
      ext α
      simp) o' o k
  -- The chart `e₁'` of `Z_JK` computes the cross product in `X_J`.
  have hnat := Ψ.localHomologySliceCross_comp_localHomologyIso_hom hD e₁' e₁ hC₁' hC₁ hxe₁' hye₁
    hxΨ hΨx (fun _ _ _ _ ↦ by simp [e₁']) o k
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hnat
  rw [← reassoc_of% hnat, hslice, localHomologySdiffCross_def]

/-- **The cocycle condition for the coordinate changes of orientation lines.** For `I ⊆ J ⊆ K` and
a point `x` of `Z_IK ⊆ Z_JK` over the regular locus of `X_I`, the coordinate change of `o` from
`X_I` to `X_J` at `ψ_JK x`, followed by that of `o'` from `X_J` to `X_K` at `x`, is the coordinate
change of `o' × o` from `X_I` to `X_K` at `x`. -/
@[reassoc]
theorem localHomologyCoordinateChange_comp {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (x : kuranishiZeroSet 𝒜.kuranishi J K) (hxI : x.val ∈ kuranishiZeroSet 𝒜.kuranishi I K)
    (hx : 𝒜.footprintMap (hIJ.trans hJK) ⟨x, hxI⟩ ∈ 𝒜.regLocus I) {s r : ℕ}
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(K \ J)) → E α)) s)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ)
    (hy : 𝒜.footprintMap hIJ ⟨𝒜.footprintMap hJK x,
        (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK x).1 hxI⟩ ∈ 𝒜.regLocus I :=
      (𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI).symm ▸ hx)
    (hxJ : 𝒜.footprintMap hJK x ∈ 𝒜.regLocus J :=
      𝒜.mem_regLocus_of_footprintMap_mem hIJ _ hy) :
    𝒜.localHomologyCoordinateChange hIJ ⟨𝒜.footprintMap hJK x,
          (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK x).1 hxI⟩ hy o k ≫
        𝒜.localHomologyCoordinateChange hJK x hxJ o' (r + k) =
      eqToHom (by rw [𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI]) ≫
        𝒜.localHomologyCoordinateChange (hIJ.trans hJK) ⟨x, hxI⟩ hx
          (localHomologySdiffCross hIJ hJK o' o) k ≫
        eqToHom (by rw [Nat.add_assoc]) := by
  obtain ⟨Ψ, hxΨ, hΨ⟩ := 𝒜.isLocalHomeomorphOn_footprintMap hJK x hxJ
  obtain ⟨Ψ₁, hyΨ₁, hΨ₁⟩ := 𝒜.isLocalHomeomorphOn_footprintMap hIJ _ hy
  obtain ⟨Ψ₂, hxΨ₂, hΨ₂⟩ := 𝒜.isLocalHomeomorphOn_footprintMap (hIJ.trans hJK) _ hx
  obtain ⟨_, -, e₁, hye₁, he₁⟩ := 𝒜.exists_openPartialHomeomorph_fst hIJ _ hy
  obtain ⟨_, -, e₂, hxe₂, he₂⟩ := 𝒜.exists_openPartialHomeomorph_fst hJK x hxJ
  obtain ⟨_, -, e, hxe, he⟩ := 𝒜.exists_openPartialHomeomorph_fst (hIJ.trans hJK) _ hx
  -- `Z_IK`, as a subset of `Z_JK`, is the preimage of `Z_IJ` under `ψ_JK`.
  let x₁ : (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
    Set (kuranishiZeroSet 𝒜.kuranishi J K)) := ⟨x, hxI⟩
  let y : kuranishiZeroSet 𝒜.kuranishi I J :=
    ⟨𝒜.footprintMap hJK x, (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK x).1 hxI⟩
  have : Nonempty (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
    Set (kuranishiZeroSet 𝒜.kuranishi J K)) := ⟨x₁⟩
  have : Nonempty (kuranishiZeroSet 𝒜.kuranishi I J) := ⟨y⟩
  have hD : Ψ.IsImage (Subtype.val ⁻¹' kuranishiZeroSet 𝒜.kuranishi I K :
      Set (kuranishiZeroSet 𝒜.kuranishi J K)) (kuranishiZeroSet 𝒜.kuranishi I J) :=
    fun z _ ↦ (hΨ ▸ 𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem hJK z).symm
  have hbase := 𝒜.localHomologyIso_inv_comp_localHomologyMap_preimageVal hIJ hJK
    (kuranishiZeroSet_mono 𝒜.kuranishi hIJ K) (x := x₁)
    (y := y) (ψ := Ψ.subtypeMap hD) ((Ψ.subtypeMap_source hD).symm ▸ hxΨ)
    (Subtype.ext ((Ψ.coe_subtypeMap_apply hD hxΨ).trans (congrFun hΨ.symm x)))
    (fun z hz ↦ hΨ ▸ Ψ.coe_subtypeMap_apply hD ((Ψ.subtypeMap_source hD).le hz)) hΨ₁ hΨ₂ hyΨ₁
    hxΨ₂ (congrFun hΨ₁.symm y) (congrFun hΨ₂.symm _)
    (𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI).symm k
    (Homeomorph.preimage_singleton_subset_of_apply_eq (Homeomorph.Set.preimageVal_apply _ x₁))
    (by rw [𝒜.footprintMap_footprintMap_mk hIJ hJK x hxI])
  rw [𝒜.localHomologyCoordinateChange_eq hIJ y hy e₁ hye₁ he₁,
    𝒜.localHomologyCoordinateChange_eq hJK x hxJ e₂ hxe₂ he₂,
    𝒜.localHomologyCoordinateChange_eq (hIJ.trans hJK) _ hx e hxe he,
    𝒜.localHomologyFootprintMapIso_eq_localHomologyIso _ hIJ y hy Ψ₁ hyΨ₁
      (Filter.Eventually.of_forall fun z ↦ (congrFun hΨ₁ z).symm),
    𝒜.localHomologyFootprintMapIso_eq_localHomologyIso _ hJK x hxJ Ψ hxΨ
      (Filter.Eventually.of_forall fun z ↦ (congrFun hΨ z).symm),
    𝒜.localHomologyFootprintMapIso_eq_localHomologyIso _ (hIJ.trans hJK) _ hx Ψ₂ hxΨ₂
      (Filter.Eventually.of_forall fun z ↦ (congrFun hΨ₂ z).symm)]
  simp only [Category.assoc]
  rw [𝒜.localHomologySliceCross_comp_inv_comp_localHomologySliceCross hIJ hJK (x := x₁) hΨ hD hxΨ
    (congrFun hΨ.symm x) he₁ he₂ he hye₁ hxe₂ hxe o' o k, reassoc_of% hbase]

end ImplicitAtlas

end TauCeti
