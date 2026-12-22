/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Hochschild homology over a commutative algebra

For a commutative `k`-algebra `R`, the Hochschild chains with coefficients in an `R`-bimodule
`M` are `R`-modules through the left action on the coefficient factor. The boundary is
`R`-linear, since the left and right actions on `M` commute and `R` is commutative. Thus the
Hochschild complex and its homology can be formed in `ModuleCat R`. Restriction of scalars to
`k` recovers the classical complex and its homology.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, §9.2.
-/

public section

noncomputable section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The Hochschild boundary commutes with the action on the coefficient factor. -/
theorem hochschildBoundary_smul (n : ℕ) (r : R) (x : hochschildChains k R M (n + 1)) :
    hochschildBoundary k R M n (r • x) = r • hochschildBoundary k R M n x := by
  have h (j : ℕ) (y : hochschildChains k R M j) :
      hochschildChainsMap (AlgHom.id k R) (Algebra.lsmul k k M r) j y = r • y := by
    rw [hochschildChainsMap_id_eq_rTensor, TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor]
  have he := hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k R)
    (Algebra.lsmul k k M r) (fun a m ↦ smul_comm r a m) (fun a m ↦ smul_comm r (op a) m) n
  simpa only [LinearMap.comp_apply, h] using LinearMap.congr_fun he x

variable (k R M)

/-- The Hochschild boundary as a linear map over the commutative algebra `R`. -/
def hochschildBoundaryOver (n : ℕ) :
    hochschildChains k R M (n + 1) →ₗ[R] hochschildChains k R M n where
  toFun := hochschildBoundary k R M n
  map_add' := map_add _
  map_smul' := hochschildBoundary_smul n

/-- The `R`-linear boundary acts by the classical Hochschild boundary. -/
@[simp]
theorem hochschildBoundaryOver_apply (n : ℕ) (x : hochschildChains k R M (n + 1)) :
    hochschildBoundaryOver k R M n x = hochschildBoundary k R M n x :=
  (rfl)

/-- The Hochschild chain complex over the commutative algebra `R`. -/
abbrev hochschildChainComplexOver : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (hochschildChains k R M n))
    (fun n ↦ ModuleCat.ofHom (hochschildBoundaryOver k R M n)) fun n ↦ by
      ext x
      simp

/-- The term of degree `n` is the Hochschild chain module with scalars acting on the
coefficient factor. -/
@[simp]
theorem hochschildChainComplexOver_X (n : ℕ) :
    (hochschildChainComplexOver k R M).X n = ModuleCat.of R (hochschildChains k R M n) :=
  (rfl)

/-- The differential of the `R`-linear Hochschild complex is the `R`-linear boundary. -/
theorem hochschildChainComplexOver_d (n : ℕ) :
    (hochschildChainComplexOver k R M).d (n + 1) n =
      ModuleCat.ofHom (hochschildBoundaryOver k R M n) :=
  ChainComplex.of_d (fun j ↦ ModuleCat.of R (hochschildChains k R M j))
    (fun j ↦ ModuleCat.ofHom (hochschildBoundaryOver k R M j)) n

/-- Restricting the `R`-linear Hochschild complex along `k → R` recovers the usual complex. -/
def hochschildChainComplexOverRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).obj
        (hochschildChainComplexOver k R M) ≅ hochschildChainComplex k R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
      (hochschildChains k R M n)) (by
    intro i j hij
    simp only [ComplexShape.down_Rel] at hij
    subst i
    rw [Functor.mapHomologicalComplex_obj_d, hochschildChainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    -- Identify the terms of the two complexes with their tensor-product carriers.
    let x' : hochschildChains k R M (j + 1) := x
    have he := congrArg ((ModuleCat.restrictScalars (algebraMap k R)).map)
      (hochschildChainComplexOver_d k R M j)
    have hx := congrArg (fun g ↦ g x) he
    exact (congrArg (hochschildBoundary k R M j)
      (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ x')).trans
      ((ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _
        (hochschildBoundary k R M j x')).symm.trans
        (congrArg (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
          (hochschildChains k R M j)).hom hx.symm)))

/-- The comparison after restriction of scalars is the identity on the underlying tensors. -/
theorem hochschildChainComplexOverRestrictScalarsIso_hom_f_apply (n : ℕ)
    (x : hochschildChains k R M n) :
    (hochschildChainComplexOverRestrictScalarsIso k R M).hom.f n x = x :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ x

/-- Hochschild homology of a commutative algebra, with its module structure over that algebra. -/
abbrev hochschildHomologyOver (n : ℕ) : ModuleCat.{u} R :=
  (hochschildChainComplexOver k R M).homology n

/-- The underlying `k`-module of `R`-linear Hochschild homology is classical Hochschild homology. -/
def hochschildHomologyOverRestrictScalarsIso (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).obj (hochschildHomologyOver k R M n) ≅
      hochschildHomology k R M n :=
  let F := ModuleCat.restrictScalars (algebraMap k R)
  ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).app
    (hochschildChainComplexOver k R M)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (hochschildChainComplexOverRestrictScalarsIso k R M)

section Coefficients

variable {k R M} {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [Module Rᵐᵒᵖ N]
  [IsScalarTower k R N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R Rᵐᵒᵖ N]

/-- A bimodule homomorphism induces an `R`-linear map of Hochschild chain complexes. -/
def _root_.LinearMap.hochschildChainComplexOverMap (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    hochschildChainComplexOver k R M ⟶ hochschildChainComplexOver k R N :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^n R) f)) fun n ↦ by
    rw [hochschildChainComplexOver_d, hochschildChainComplexOver_d]
    apply ModuleCat.hom_ext
    have h := hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k R)
      (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr n
    rw [hochschildChainsMap_id_eq_rTensor, hochschildChainsMap_id_eq_rTensor] at h
    exact LinearMap.ext fun x ↦ LinearMap.congr_fun h x

/-- The coefficient map induces its tensor product with the identity in each degree. -/
@[simp]
theorem _root_.LinearMap.hochschildChainComplexOverMap_f (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    (f.hochschildChainComplexOverMap hr).f n = ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^n R) f) :=
  (rfl)

/-- The identity on coefficients induces the identity on the `R`-linear Hochschild complex. -/
@[simp]
theorem _root_.LinearMap.hochschildChainComplexOverMap_id :
    (LinearMap.id : M →ₗ[R] M).hochschildChainComplexOverMap (k := k) (fun _ _ ↦ rfl) =
      𝟙 (hochschildChainComplexOver k R M) := by
  ext n
  simp

variable {P : Type u} [AddCommGroup P] [Module k P] [Module R P] [Module Rᵐᵒᵖ P]
  [IsScalarTower k R P] [IsScalarTower k Rᵐᵒᵖ P] [SMulCommClass R Rᵐᵒᵖ P]

/-- The `R`-linear maps of Hochschild chain complexes compose. -/
theorem _root_.LinearMap.hochschildChainComplexOverMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ (a : R) (m : M), f (op a • m) = op a • f m)
    (hg : ∀ (a : R) (m : N), g (op a • m) = op a • g m) :
    (g ∘ₗ f).hochschildChainComplexOverMap (k := k) (fun a m ↦ by simp [hf, hg]) =
      f.hochschildChainComplexOverMap hf ≫ g.hochschildChainComplexOverMap hg := by
  ext n
  simp [TensorProduct.AlgebraTensorModule.rTensor_comp]

end Coefficients

end TauCeti
