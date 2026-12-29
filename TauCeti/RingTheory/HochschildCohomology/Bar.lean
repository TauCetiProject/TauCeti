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
* `TauCeti.hochschildBarComplexHomEquiv`: its inverse, as a bijection between `Cⁿ(A, M)` and the
  morphisms from the `n`th term of the bar complex to `M`.
* `TauCeti.hochschildBarCochainIso`: the isomorphism of complexes `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`.

## Main results

* `TauCeti.hochschildBarChainsHomEquiv_comp_hochschildBarBoundary`: the bijection turns
  precomposition with `b'` into the Hochschild coboundary.
* `TauCeti.d_comp_hochschildBarComplexHomEquiv`: the same for the morphisms out of the bar complex.
* `TauCeti.hochschildBarComplexHomEquiv_hom_tmul_tprod`: the map out of the bar complex that
  corresponds to a cochain `f` is `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁ ↦ a₀ f(a₁, …, aₙ) aₙ₊₁`.
* `TauCeti.hochschildBarComplexHomEquiv_zero`: in degree zero, the map that corresponds to a central
  element `m` is the augmentation `B₀(A) ⟶ A` followed by `a ↦ a m`.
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

-- The base ring acts on morphisms of `Aᵉ`-modules by the linear structure of the category
-- `ModuleCat.Algebra.instLinear`, and not by its given action on the target `M`, which instance
-- search would find first.
attribute [local instance high] Linear.homModule

/-- The bijection between the Hochschild cochains `Cⁿ(A, M)` and the morphisms of `Aᵉ`-modules from
the `n`th term of the bar complex of `A` to `M`, sending `f` to
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁ ↦ a₀ f(a₁, …, aₙ) aₙ₊₁`. It is the inverse of
`TauCeti.hochschildBarChainsHomEquiv`, read in the category of `Aᵉ`-modules. The base ring acts on
the morphisms through `k → Aᵉ`, which is its given action on `M`; the two actions are compared by
`ModuleCat.homLinearEquivOfLinearEquiv`. -/
noncomputable def hochschildBarComplexHomEquiv (n : ℕ) :
    ((Fin n → A) →ₘₗ[k] M) ≃ₗ[k]
      ((hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :=
  ((ModuleCat.homLinearEquivOfLinearEquiv k (LinearEquiv.refl (A ⊗[k] Aᵐᵒᵖ) M)
    (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n))).trans
      (hochschildBarChainsHomEquiv k A M n)).symm

section HomEquiv

variable {k A M} {n : ℕ}

-- In the proofs below, the term `(hochschildBarComplex k A).X n` is the module of bar chains by
-- `hochschildBarComplex_X`, a definitional equality that `rw` does not see through. Hence
-- `ModuleCat.hom_ofHom` and `ModuleCat.hom_comp`, which hold by `rfl`, are applied as terms.

/-- The cochain attached to a morphism `φ` out of the bar complex is the cochain attached to the
underlying bimodule map. By `TauCeti.hochschildBarChainsHomEquiv_apply` it is
`(a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1)`. -/
theorem hochschildBarComplexHomEquiv_symm_apply
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :
    (hochschildBarComplexHomEquiv k A M n).symm φ = hochschildBarChainsHomEquiv k A M n φ.hom :=
  congrArg (hochschildBarChainsHomEquiv k A M n) <| LinearMap.ext fun x ↦
    ModuleCat.homLinearEquivOfLinearEquiv_apply k (.refl _ M) φ x

/-- The morphism out of the bar complex attached to a cochain is the bimodule map out of the bar
chains attached to it. -/
theorem hochschildBarComplexHomEquiv_apply (f : (Fin n → A) →ₘₗ[k] M) :
    hochschildBarComplexHomEquiv k A M n f =
      ModuleCat.ofHom ((hochschildBarChainsHomEquiv k A M n).symm f) :=
  (LinearEquiv.eq_symm_apply _).1 <|
    ((hochschildBarComplexHomEquiv_symm_apply _).trans (LinearEquiv.apply_symm_apply _ f)).symm

/-- The value of the morphism attached to a cochain `f` on a tensor with outer factors `a` and `b`
is `a f(v) b`. -/
@[simp]
theorem hochschildBarComplexHomEquiv_hom_tmul_tprod (f : (Fin n → A) →ₘₗ[k] M) (a b : A)
    (v : Fin n → A) :
    (hochschildBarComplexHomEquiv k A M n f).hom
        (.of (a ⊗ₜ op b) ⊗ₜ tprod k v : hochschildBarChains k A n) = a • op b • f v := by
  rw [hochschildBarComplexHomEquiv_apply]
  exact hochschildBarChainsHomEquiv_symm_tmul_tprod f a b v

/-- The differential of the bar complex corresponds to the Hochschild coboundary, with no sign. -/
theorem d_comp_hochschildBarComplexHomEquiv (f : (Fin n → A) →ₘₗ[k] M) :
    (hochschildBarComplex k A).d (n + 1) n ≫ hochschildBarComplexHomEquiv k A M n f =
      hochschildBarComplexHomEquiv k A M (n + 1) (hochschildBimoduleCoboundary k A M n f) := by
  rw [← LinearEquiv.symm_apply_eq, hochschildBarComplexHomEquiv_symm_apply, hochschildBarComplex_d,
    hochschildBarComplexHomEquiv_apply]
  exact (hochschildBarChainsHomEquiv_comp_hochschildBarBoundary _).trans <|
    congrArg _ (LinearEquiv.apply_symm_apply _ f)

/-- The morphism out of the bar complex attached to a Hochschild cocycle is a cocycle. -/
theorem d_comp_hochschildBarComplexHomEquiv_eq_zero (ψ : hochschildBimoduleCocycles k A M n) :
    (hochschildBarComplex k A).d (n + 1) n ≫
      hochschildBarComplexHomEquiv k A M n ψ = 0 := by
  rw [d_comp_hochschildBarComplexHomEquiv,
    (mem_hochschildBimoduleCocycles_iff ..).1 ψ.property, map_zero]

/-- The bijection between cochains and morphisms out of the bar complex is natural in the
bimodule. -/
theorem hochschildBarComplexHomEquiv_comp_ofHom {N : Type u} [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] (g : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (f : (Fin n → A) →ₘₗ[k] M) :
    hochschildBarComplexHomEquiv k A M n f ≫ ModuleCat.ofHom g =
      hochschildBarComplexHomEquiv k A N n ((g.restrictScalars k).compMultilinearMap f) := by
  rw [← LinearEquiv.symm_apply_eq, hochschildBarComplexHomEquiv_symm_apply,
    hochschildBarComplexHomEquiv_apply]
  exact (hochschildBarChainsHomEquiv_linearMap_comp g _).trans <|
    congrArg _ (LinearEquiv.apply_symm_apply _ f)

-- The action `(a ⊗ op b) • c = a * c * b` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop in
/-- The morphism `B₀(A) ⟶ M` attached to a central element is the augmentation `B₀(A) ⟶ A`
followed by the map `A → M` attached to this element. -/
theorem hochschildBarComplexHomEquiv_zero (ψ : hochschildBimoduleCocycles k A M 0) :
    hochschildBarComplexHomEquiv k A M 0 ψ.val =
      (hochschildBarπ k A).f 0 ≫
        ModuleCat.ofHom (hochschildBimoduleCocyclesZeroEquivHom k A M ψ) := by
  refine (LinearEquiv.eq_symm_apply _).1 (MultilinearMap.ext fun v ↦ ?_)
  rw [hochschildBarComplexHomEquiv_symm_apply]
  -- The terms of the two complexes in degree zero are the bar chains and `A` by definition
  -- (`hochschildBarComplex_X`, `ChainComplex.single₀_obj_zero`), which `rw` does not see through.
  -- Hence `ModuleCat.hom_comp`, which holds by `rfl`, is applied by `refine`.
  refine .trans ?_ ((hochschildBarChainsHomEquiv_apply _ v).trans <|
    congrArg (hochschildBimoduleCocyclesZeroEquivHom k A M ψ)
      (hochschildBarπ_f_zero_hom_apply k A _)).symm
  rw [hochschildBarAugmentation_tmul_tprod, hochschildBimoduleCocyclesZeroEquivHom_apply, mul_one,
    one_smul, Subsingleton.elim v 0]

end HomEquiv

/-- **The Hochschild cochain complex is the complex of bimodule maps out of the bar complex**,
`Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`, by `φ ↦ ((a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1))`. -/
noncomputable def hochschildBarCochainIso :
    (hochschildBarComplex k A).linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ≅
      hochschildBimoduleCochainComplex k A M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (hochschildBarComplexHomEquiv k A M n).symm.toModuleIso ≪≫
      (hochschildBimoduleCochainComplexXIso k A M n).symm) (by
      rintro n _ rfl
      rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A M (n + 1)).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hochschildBimoduleCochainComplex_d,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      refine ModuleCat.hom_ext (LinearMap.ext fun
        (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      obtain ⟨f, rfl⟩ := (hochschildBarComplexHomEquiv k A M n).surjective φ
      rw [ChainComplex.linearYonedaObj_d_apply, d_comp_hochschildBarComplexHomEquiv,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply])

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
  simpa [hochschildBarCochainIso] using hochschildBarComplexHomEquiv_symm_apply φ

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
  simpa [hochschildBarCochainIso] using hochschildBarComplexHomEquiv_apply _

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
