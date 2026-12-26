/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
public import TauCeti.RingTheory.HochschildHomology.Bar.Resolution
import TauCeti.Algebra.Category.ModuleCat.Algebra

/-!
# Hochschild cochains as bimodule maps out of the bar complex

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`, and
let `M` be an `A`-bimodule over `k`, that is, an `Aᵉ`-module by `(a ⊗ op b) • m = a • op b • m`.
Evaluation on the tensors with outer factors `1`,

```text
φ ↦ ((a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1)),
```

is an isomorphism of cochain complexes `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`, over every `k` and with no
hypothesis on `A`. It is natural in `M`. The differential of the left side is precomposition with
the differential `b'` of the bar complex, with no sign.

The `Aᵉ`-module structure on `M` is Mathlib's `TensorProduct.Algebra.module`, a local instance here
as in Mathlib. It is given low priority so that it does not compete with the structure of the
bar chains.

## Main definitions

* `TauCeti.hochschildBarChainsHomEquiv`: the bijection `Hom_{Aᵉ}(Bₙ(A), M) ≃ Cⁿ(A, M)`.
* `TauCeti.hochschildBarCochainIso`: the isomorphism of complexes `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`.

## Main results

* `TauCeti.hochschildBarChainsHomEquiv_comp_hochschildBarBoundary`: the bijection turns
  precomposition with `b'` into the Hochschild coboundary.
* `TauCeti.linearYonedaObjMap_comp_hochschildBarCochainIso_hom`: naturality in the bimodule.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, §5.2.
* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Transactions of the American Mathematical Society **102** (1962), §5.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti

universe u

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module

section Cochains

variable (k A : Type u) (M : Type*) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

variable {k A M} in
/-- The value of a bimodule map out of the bar chains on a tensor with outer factors `a` and `b` is
`a ⊗ op b` times its value on the tensor with outer factors `1`. -/
private theorem apply_tmul_tprod_eq_smul {n : ℕ} (φ : hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M)
    (a b : A) (v : Fin n → A) :
    φ (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      (a ⊗ₜ[k] op b) • φ (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k v) := by
  rw [← map_smul, TensorProduct.smul_tmul', InnerBimodule.tmul_smul_of_tmul, mul_one, one_mul]

/-- **Hochschild cochains are bimodule maps out of the bar chains.** An `Aᵉ`-linear map
`φ : Bₙ(A) → M` is determined by the cochain `(a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1)`, and every
cochain arises. -/
noncomputable def hochschildBarChainsHomEquiv (n : ℕ) :
    (hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M) ≃ₗ[k] ((Fin n → A) →ₘₗ[k] M) where
  toFun φ := (φ.restrictScalars k ∘ₗ
    TensorProduct.mk k (InnerBimodule k A) (⨂[k]^n A) (.of (1 ⊗ₜ op 1))).compMultilinearMap
      (tprod k)
  map_add' _ _ := MultilinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ rfl
  invFun f := (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) ((⨂[k]^n A) →ₗ[k] M) (lift f))) ∘ₗ
      (hochschildBarChainsEquiv k A n).toLinearMap
  left_inv φ := by
    refine LinearMap.restrictScalars_injective k (hochschildBarChains_hom_ext fun a b v ↦ ?_)
    simpa using (apply_tmul_tprod_eq_smul φ a b v).symm
  right_inv f := by
    ext v
    simp [TensorProduct.Algebra.smul_def]

variable {k A M} {n : ℕ}

/-- The cochain of a bimodule map out of the bar chains. -/
@[simp]
theorem hochschildBarChainsHomEquiv_apply (φ : hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M)
    (v : Fin n → A) :
    hochschildBarChainsHomEquiv k A M n φ v = φ (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k v) :=
  (rfl)

/-- A bimodule map out of the bar chains in terms of its cochain. -/
theorem apply_tmul_tprod_eq_smul_hochschildBarChainsHomEquiv
    (φ : hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M) (a b : A) (v : Fin n → A) :
    φ (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      a • op b • hochschildBarChainsHomEquiv k A M n φ v := by
  rw [apply_tmul_tprod_eq_smul, TensorProduct.Algebra.smul_def, hochschildBarChainsHomEquiv_apply]

/-- The bimodule map of a cochain `f` sends `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ₊₁` to `a₀ f(a₁, …, aₙ) aₙ₊₁`. -/
@[simp]
theorem hochschildBarChainsHomEquiv_symm_tmul_tprod (f : (Fin n → A) →ₘₗ[k] M) (a b : A)
    (v : Fin n → A) :
    (hochschildBarChainsHomEquiv k A M n).symm f (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      a • op b • f v := by
  rw [apply_tmul_tprod_eq_smul_hochschildBarChainsHomEquiv, LinearEquiv.apply_symm_apply]

/-- Precomposition with the differential `b'` of the bar complex is the Hochschild coboundary, with
no sign. -/
theorem hochschildBarChainsHomEquiv_comp_hochschildBarBoundary
    (φ : hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M) :
    hochschildBarChainsHomEquiv k A M (n + 1) (φ ∘ₗ hochschildBarBoundary k A n) =
      hochschildBimoduleCoboundary k A M n (hochschildBarChainsHomEquiv k A M n φ) := by
  ext v
  rw [hochschildBarChainsHomEquiv_apply, LinearMap.comp_apply, hochschildBarBoundary_tmul_tprod,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [map_add, map_sum, map_zsmul, apply_tmul_tprod_eq_smul_hochschildBarChainsHomEquiv,
    one_mul, mul_one]
  simp only [op_one, one_smul]

/-- The bijection between bimodule maps out of the bar chains and cochains is natural in the
bimodule. -/
theorem hochschildBarChainsHomEquiv_linearMap_comp {N : Type*} [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N)
    (φ : hochschildBarChains k A n →ₗ[A ⊗[k] Aᵐᵒᵖ] M) :
    hochschildBarChainsHomEquiv k A N n (f ∘ₗ φ) =
      (f.restrictScalars k).compMultilinearMap (hochschildBarChainsHomEquiv k A M n φ) :=
  (rfl)

end Cochains

section Complex

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- In degree `n`, the morphisms of `Aᵉ`-modules from the bar complex to `M` are the
`n`-cochains. The base ring acts on them through `k → Aᵉ`, which is its given action on `M`; the
two actions are compared by `ModuleCat.homLinearEquivOfLinearEquiv`. -/
private noncomputable def homLinearEquiv (n : ℕ) :
    ((hochschildBarComplex k A).linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).X n ≃ₗ[k]
      ((Fin n → A) →ₘₗ[k] M) :=
  (ModuleCat.homLinearEquivOfLinearEquiv k (LinearEquiv.refl (A ⊗[k] Aᵐᵒᵖ) M)
    (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n))).trans
      (hochschildBarChainsHomEquiv k A M n)

private theorem homLinearEquiv_apply (n : ℕ)
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :
    homLinearEquiv k A M n φ = hochschildBarChainsHomEquiv k A M n φ.hom :=
  -- `homLinearEquiv` is a composite by definition, on the module of bar chains, which is the term
  -- `(hochschildBarComplex k A).X n` by `hochschildBarComplex_X`, also a definitional equality.
  congrArg (hochschildBarChainsHomEquiv k A M n) <| LinearMap.ext fun x ↦
    ModuleCat.homLinearEquivOfLinearEquiv_apply k (.refl _ M) φ x

private theorem homLinearEquiv_symm_apply (n : ℕ) (f : (Fin n → A) →ₘₗ[k] M) :
    (homLinearEquiv k A M n).symm f =
      ModuleCat.ofHom ((hochschildBarChainsHomEquiv k A M n).symm f) :=
  -- As above, the bar chains are the term `(hochschildBarComplex k A).X n` by definition.
  (homLinearEquiv k A M n).symm_apply_eq.2 <|
    ((homLinearEquiv_apply k A M n _).trans (LinearEquiv.apply_symm_apply _ f)).symm

/-- **The Hochschild cochain complex is the complex of bimodule maps out of the bar complex**,
`Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`, by `φ ↦ ((a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1))`. -/
noncomputable def hochschildBarCochainIso :
    (hochschildBarComplex k A).linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ≅
      hochschildBimoduleCochainComplex k A M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (homLinearEquiv k A M n).toModuleIso ≪≫
      (hochschildBimoduleCochainComplexXIso k A M n).symm) (by
      rintro n _ rfl
      rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A M (n + 1)).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hochschildBimoduleCochainComplex_d,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      refine ModuleCat.hom_ext (LinearMap.ext fun
        (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [homLinearEquiv_apply, ChainComplex.linearYonedaObj_d_apply, homLinearEquiv_apply,
        hochschildBarComplex_d]
      -- `φ.hom` is typed on the term `(hochschildBarComplex k A).X n`, which is the module of bar
      -- chains by `hochschildBarComplex_X`, a definitional equality that `rw` does not see through.
      -- Hence `ModuleCat.hom_comp`, which holds by `rfl`, is also applied by `exact`.
      exact (hochschildBarChainsHomEquiv_comp_hochschildBarBoundary φ.hom).symm)

variable {k A M}

/-- The cochain of a morphism `φ : Bₙ(A) ⟶ M` of `Aᵉ`-modules is
`(a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1)`. -/
-- `simp↓`, as for `ChainComplex.linearYonedaObjMap_f_hom_apply`: the lemma has to fire before
-- `ChainComplex.linearYonedaObj_X` rewrites the types in the left-hand side.
@[simp↓]
theorem hochschildBimoduleCochainComplexXIso_hochschildBarCochainIso_hom_f_apply (n : ℕ)
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :
    (hochschildBimoduleCochainComplexXIso k A M n).hom
        ((hochschildBarCochainIso k A M).hom.f n φ) =
      hochschildBarChainsHomEquiv k A M n φ.hom := by
  simpa [hochschildBarCochainIso] using homLinearEquiv_apply k A M n φ

/-- The morphism `Bₙ(A) ⟶ M` of `Aᵉ`-modules of a cochain `f` is
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ₊₁ ↦ a₀ f(a₁, …, aₙ) aₙ₊₁`. -/
-- `simp↓`, as for `ChainComplex.linearYonedaObjMap_f_hom_apply`: the lemma has to fire before
-- `ChainComplex.linearYonedaObj_X` rewrites the types in the left-hand side.
@[simp↓]
theorem hochschildBarCochainIso_inv_f_apply (n : ℕ)
    (x : (hochschildBimoduleCochainComplex k A M).X n) :
    (hochschildBarCochainIso k A M).inv.f n x =
      ModuleCat.ofHom ((hochschildBarChainsHomEquiv k A M n).symm
        ((hochschildBimoduleCochainComplexXIso k A M n).hom x)) := by
  simpa [hochschildBarCochainIso] using homLinearEquiv_symm_apply k A M n _

variable {N : Type u} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- The isomorphism `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)` is natural in the bimodule `M`. -/
@[reassoc]
theorem linearYonedaObjMap_comp_hochschildBarCochainIso_hom (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    (hochschildBarComplex k A).linearYonedaObjMap k (ModuleCat.ofHom f) ≫
        (hochschildBarCochainIso k A N).hom =
      (hochschildBarCochainIso k A M).hom ≫ f.hochschildBimoduleCochainComplexMap := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A N n).hom]
  refine ConcreteCategory.hom_ext _ _ fun
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc, ConcreteCategory.comp_apply,
    LinearMap.hochschildBimoduleCochainComplexMap_f,
    ↓ChainComplex.linearYonedaObjMap_f_hom_apply,
    ↓hochschildBimoduleCochainComplexXIso_hochschildBarCochainIso_hom_f_apply]
  -- `φ.hom` is typed on the term `(hochschildBarComplex k A).X n`, which is the module of bar
  -- chains by `hochschildBarComplex_X`, a definitional equality that `simp` does not see through.
  -- Hence `ModuleCat.hom_comp`, which holds by `rfl`, is also applied by `exact`.
  exact hochschildBarChainsHomEquiv_linearMap_comp f φ.hom

end Complex

end TauCeti
