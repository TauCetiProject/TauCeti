/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Hochschild cohomology over a commutative algebra

For a commutative `k`-algebra `R` and an `R`-bimodule `M`, the Hochschild coboundary on
`k`-multilinear maps is `R`-linear for the pointwise left action on their values. This makes
Hochschild cohomology an `R`-module, with a comparison to the classical cohomology over `k`.
The construction allows nonsymmetric bimodules, provided the two actions commute.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, §9.2.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The bimodule Hochschild coboundary commutes with the pointwise left scalar action. -/
theorem hochschildBimoduleCoboundary_smul (n : ℕ) (r : R) (f : (Fin n → R) →ₘₗ[k] M) :
    hochschildBimoduleCoboundary k R M n (r • f) = r • hochschildBimoduleCoboundary k R M n f := by
  have h := (NonUnitalAlgHom.id k R).hochschildBimoduleCoboundary_comp_mapLinearMap
    (Algebra.lsmul k k M r) (fun a m ↦ smul_comm r a m) (fun a m ↦ smul_comm r (op a) m) n
  have he (j : ℕ) (g : (Fin j → R) →ₘₗ[k] M) :
      MultilinearMap.mapLinearMap (fun _ ↦ (NonUnitalAlgHom.id k R).toLinearMap)
        (Algebra.lsmul k k M r) g = r • g := by
    ext a
    simp
  simpa only [LinearMap.comp_apply, he] using LinearMap.congr_fun h f

variable (k R M)

/-- The Hochschild coboundary as a linear map over the commutative algebra `R`. -/
def hochschildBimoduleCoboundaryOver (n : ℕ) :
    ((Fin n → R) →ₘₗ[k] M) →ₗ[R] ((Fin (n + 1) → R) →ₘₗ[k] M) where
  toFun := hochschildBimoduleCoboundary k R M n
  map_add' := map_add _
  map_smul' := hochschildBimoduleCoboundary_smul n

/-- The `R`-linear coboundary acts by the classical Hochschild coboundary. -/
@[simp]
theorem hochschildBimoduleCoboundaryOver_apply (n : ℕ) (f : (Fin n → R) →ₘₗ[k] M) :
    hochschildBimoduleCoboundaryOver k R M n f = hochschildBimoduleCoboundary k R M n f :=
  (rfl)

/-- The Hochschild cochain complex over the commutative algebra `R`. -/
abbrev hochschildBimoduleCochainComplexOver : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M))
    (fun n ↦ ModuleCat.ofHom (hochschildBimoduleCoboundaryOver k R M n)) fun n ↦ by
      ext f
      simp

/-- The term of degree `n` is the module of cochains with the pointwise `R`-action. -/
@[simp]
theorem hochschildBimoduleCochainComplexOver_X (n : ℕ) :
    (hochschildBimoduleCochainComplexOver k R M).X n = ModuleCat.of R ((Fin n → R) →ₘₗ[k] M) :=
  (rfl)

/-- The differential of the `R`-linear Hochschild cochain complex is the `R`-linear coboundary. -/
theorem hochschildBimoduleCochainComplexOver_d (n : ℕ) :
    (hochschildBimoduleCochainComplexOver k R M).d n (n + 1) =
      ModuleCat.ofHom (hochschildBimoduleCoboundaryOver k R M n) :=
  CochainComplex.of_d (fun j ↦ ModuleCat.of R ((Fin j → R) →ₘₗ[k] M))
    (fun j ↦ ModuleCat.ofHom (hochschildBimoduleCoboundaryOver k R M j)) n

/-- Restricting the `R`-linear Hochschild cochain complex along `k → R` recovers the classical
complex. -/
def hochschildBimoduleCochainComplexOverRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).obj
        (hochschildBimoduleCochainComplexOver k R M) ≅ hochschildBimoduleCochainComplex k R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ by
      letI : IsScalarTower k R ((Fin n → R) →ₘₗ[k] M) := FunLike.isScalarTower
      exact ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R) ((Fin n → R) →ₘₗ[k] M) ≪≫
        (hochschildBimoduleCochainComplexXIso k R M n).symm) (by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst j
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k R M (i + 1)).hom]
    simp only [Category.assoc, hochschildBimoduleCochainComplex_d,
      Functor.mapHomologicalComplex_obj_d]
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun f ↦ ?_
    -- Identify each term with its underlying multilinear maps and use the identity comparison.
    let f' : (Fin i → R) →ₘₗ[k] M := f
    let (n : ℕ) : IsScalarTower k R ((Fin n → R) →ₘₗ[k] M) := FunLike.isScalarTower
    have he := congrArg ((ModuleCat.restrictScalars (algebraMap k R)).map)
      (hochschildBimoduleCochainComplexOver_d k R M i)
    have hf := congrArg (fun g ↦ g f) he
    exact (congrArg (hochschildBimoduleCoboundary k R M i)
      (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ f')).trans
      ((ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _
        (hochschildBimoduleCoboundary k R M i f')).symm.trans
        (congrArg (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
          ((Fin (i + 1) → R) →ₘₗ[k] M)).hom hf.symm)))

/-- The comparison after restriction of scalars is the identity on the underlying cochains. -/
theorem hochschildBimoduleCochainComplexOverRestrictScalarsIso_hom_f_apply (n : ℕ)
    (f : (Fin n → R) →ₘₗ[k] M) :
    (hochschildBimoduleCochainComplexXIso k R M n).hom
      ((hochschildBimoduleCochainComplexOverRestrictScalarsIso k R M).hom.f n f) = f := by
  let : IsScalarTower k R ((Fin n → R) →ₘₗ[k] M) := FunLike.isScalarTower
  -- The component is the restricted-scalar identification followed by the inverse term iso.
  exact (Iso.inv_hom_id_apply (hochschildBimoduleCochainComplexXIso k R M n)
    ((ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R) ((Fin n → R) →ₘₗ[k] M)).hom f)).trans
    (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ f)

/-- Hochschild cohomology of a commutative algebra, with its module structure over that algebra. -/
abbrev hochschildBimoduleCohomologyOver (n : ℕ) : ModuleCat.{u} R :=
  (hochschildBimoduleCochainComplexOver k R M).homology n

/-- The underlying `k`-module of `R`-linear Hochschild cohomology is classical Hochschild
cohomology. -/
def hochschildBimoduleCohomologyOverRestrictScalarsIso (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).obj (hochschildBimoduleCohomologyOver k R M n) ≅
      hochschildBimoduleCohomology k R M n :=
  let F := ModuleCat.restrictScalars (algebraMap k R)
  ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).app
    (hochschildBimoduleCochainComplexOver k R M)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (hochschildBimoduleCochainComplexOverRestrictScalarsIso k R M)

section Coefficients

variable {k R M} {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [Module Rᵐᵒᵖ N]
  [IsScalarTower k R N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R Rᵐᵒᵖ N]

/-- A bimodule homomorphism induces an `R`-linear map of Hochschild cochain complexes. -/
def _root_.LinearMap.hochschildBimoduleCochainComplexOverMap (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    hochschildBimoduleCochainComplexOver k R M ⟶ hochschildBimoduleCochainComplexOver k R N :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom
    ({ toFun := (f.restrictScalars k).compMultilinearMap
       map_add' := (f.restrictScalars k).compMultilinearMap_add
       map_smul' := fun r g ↦ MultilinearMap.ext fun a ↦ f.map_smul r (g a) } :
      ((Fin n → R) →ₘₗ[k] M) →ₗ[R] ((Fin n → R) →ₘₗ[k] N))) fun n ↦ by
    rw [hochschildBimoduleCochainComplexOver_d, hochschildBimoduleCochainComplexOver_d]
    apply ModuleCat.hom_ext
    have h := (NonUnitalAlgHom.id k R).hochschildBimoduleCoboundary_comp_mapLinearMap
      (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr n
    have he (j : ℕ) : MultilinearMap.mapLinearMap
        (fun _ : Fin j ↦ (NonUnitalAlgHom.id k R).toLinearMap) (f.restrictScalars k) =
          (f.restrictScalars k).compMultilinearMapₗ k :=
      MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ _
    rw [he, he] at h
    exact LinearMap.ext fun g ↦ (LinearMap.congr_fun h g).symm

/-- The `R`-linear cochain map induced by a coefficient homomorphism is postcomposition in every
arity. -/
@[simp]
theorem _root_.LinearMap.hochschildBimoduleCochainComplexOverMap_f_apply (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) {n : ℕ}
    (g : (Fin n → R) →ₘₗ[k] M) (a : Fin n → R) :
    (f.hochschildBimoduleCochainComplexOverMap hr).f n g a = f (g a) :=
  (rfl)

/-- The identity on coefficients induces the identity on the `R`-linear Hochschild cochain
complex. -/
@[simp]
theorem _root_.LinearMap.hochschildBimoduleCochainComplexOverMap_id :
    (LinearMap.id : M →ₗ[R] M).hochschildBimoduleCochainComplexOverMap (k := k) (fun _ _ ↦ rfl) =
      𝟙 (hochschildBimoduleCochainComplexOver k R M) := by
  ext n g a
  rfl

variable {P : Type u} [AddCommGroup P] [Module k P] [Module R P] [Module Rᵐᵒᵖ P]
  [IsScalarTower k R P] [IsScalarTower k Rᵐᵒᵖ P] [SMulCommClass R Rᵐᵒᵖ P]

/-- The `R`-linear maps of Hochschild cochain complexes compose. -/
theorem _root_.LinearMap.hochschildBimoduleCochainComplexOverMap_comp
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ (a : R) (m : M), f (op a • m) = op a • f m)
    (hg : ∀ (a : R) (m : N), g (op a • m) = op a • g m) :
    (g ∘ₗ f).hochschildBimoduleCochainComplexOverMap (k := k) (fun a m ↦ by simp [hf, hg]) =
      f.hochschildBimoduleCochainComplexOverMap hf ≫
        g.hochschildBimoduleCochainComplexOverMap hg := by
  ext n g a
  rfl

end Coefficients

end TauCeti
