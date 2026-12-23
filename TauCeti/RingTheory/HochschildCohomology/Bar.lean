/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
public import TauCeti.RingTheory.HochschildHomology.Bar.Relative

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

The bar complex is a relatively projective resolution of `A`
(`TauCeti.hochschildBarRelativeResolution`), so `C^•(A, M)` is homotopy equivalent to
`Hom_{Aᵉ}(P, M)` for every resolution `P` of `A` by relatively projective `Aᵉ`-modules, and
Hochschild cohomology can be computed from any such resolution.

The `Aᵉ`-module structure on `M` is Mathlib's `TensorProduct.Algebra.module`, a local instance here
as in Mathlib. It is given low priority so that it does not compete with the structure of the
bar chains.

## Main definitions

* `TauCeti.hochschildBarChainsHomEquiv`: the bijection `Hom_{Aᵉ}(Bₙ(A), M) ≃ Cⁿ(A, M)`.
* `TauCeti.hochschildBarCochainIso`: the isomorphism of complexes `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)`.
* `TauCeti.hochschildCochainHomotopyEquiv`: the homotopy equivalence of `Hom_{Aᵉ}(P, M)` with
  `C^•(A, M)`, for a relatively projective resolution `P` of `A`.
* `TauCeti.hochschildBimoduleCohomologyIsoOfResolution`: the resulting isomorphism on cohomology.

## Main results

* `TauCeti.hochschildBarChainsHomEquiv_comp_hochschildBarBoundary`: the bijection turns
  precomposition with `b'` into the Hochschild coboundary.
* `TauCeti.linearYonedaObjMap_comp_hochschildBarCochainIso_hom`: naturality in the bimodule.
* `TauCeti.linearYonedaObjMap_comp_hochschildCochainHomotopyEquiv_hom`: naturality in the bimodule
  of the comparison with a relatively projective resolution.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, §5.2.
* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Transactions of the American Mathematical Society **102** (1962), §5.
* G. Hochschild, *Relative homological algebra*, Transactions of the American Mathematical
  Society **82** (1956), 246--269.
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
    have h : (a ⊗ₜ[k] op b) • φ (.of (1 ⊗ₜ op 1) ⊗ₜ tprod k v) =
        φ (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) := by
      rw [← map_smul, TensorProduct.smul_tmul', InnerBimodule.tmul_smul_of_tmul, mul_one, one_mul]
    simpa using h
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
  rw [hochschildBarChainsHomEquiv_apply, ← TensorProduct.Algebra.smul_def (R := k), ← map_smul,
    TensorProduct.smul_tmul', InnerBimodule.tmul_smul_of_tmul, mul_one, one_mul]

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
`n`-cochains. The base ring acts on them through `k → Aᵉ`, which is its given action on `M`. -/
private noncomputable def homLinearEquiv (n : ℕ) :
    ((hochschildBarComplex k A).linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).X n ≃ₗ[k]
      ((Fin n → A) →ₘₗ[k] M) :=
  { (ModuleCat.homAddEquiv (M := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n))
        (N := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).trans
          (hochschildBarChainsHomEquiv k A M n).toAddEquiv with
    map_smul' := fun c φ ↦ MultilinearMap.ext fun v ↦
      algebraMap_smul (A ⊗[k] Aᵐᵒᵖ) c (hochschildBarChainsHomEquiv k A M n φ.hom v) }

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
      have hd := congrArg ModuleCat.Hom.hom
        (congrArg (· ≫ φ) (hochschildBarComplex_d k A n))
      exact (hochschildBarChainsHomEquiv_comp_hochschildBarBoundary φ.hom).symm.trans
        (congrArg (hochschildBarChainsHomEquiv k A M (n + 1)) hd.symm))

variable {k A M}

/-- The cochain of a morphism `φ : Bₙ(A) ⟶ M` of `Aᵉ`-modules is
`(a₁, …, aₙ) ↦ φ (1 ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ 1)`. -/
theorem hochschildBimoduleCochainComplexXIso_hochschildBarCochainIso_hom_f_apply (n : ℕ)
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :
    (hochschildBimoduleCochainComplexXIso k A M n).hom
        (((hochschildBarCochainIso k A M).hom.f n).hom φ) =
      hochschildBarChainsHomEquiv k A M n φ.hom :=
  ConcreteCategory.congr_hom (hochschildBimoduleCochainComplexXIso k A M n).inv_hom_id
    (hochschildBarChainsHomEquiv k A M n φ.hom)

variable {N : Type u} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- The map of Hochschild cochain complexes induced by a homomorphism of `A`-bimodules, given as a
linear map over the enveloping algebra. -/
noncomputable def hochschildEnvelopingCochainMap (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    hochschildBimoduleCochainComplex k A M ⟶ hochschildBimoduleCochainComplex k A N :=
  (NonUnitalAlgHom.id k A).hochschildBimoduleCochainComplexMap (f.restrictScalars k)
    (fun a x ↦ by
      simpa [TensorProduct.Algebra.smul_def] using f.map_smul (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) x)
    (fun a x ↦ by
      simpa [TensorProduct.Algebra.smul_def] using f.map_smul ((1 : A) ⊗ₜ[k] op a) x)

/-- In each degree, the map of cochain complexes induced by a homomorphism `f` of bimodules is
postcomposition with `f`. -/
@[reassoc]
theorem hochschildEnvelopingCochainMap_f (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    (hochschildEnvelopingCochainMap f).f n ≫ (hochschildBimoduleCochainComplexXIso k A N n).hom =
      (hochschildBimoduleCochainComplexXIso k A M n).hom ≫
        ModuleCat.ofHom ((f.restrictScalars k).compMultilinearMapₗ k) :=
  NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_id_f _ _ _ n

/-- The isomorphism `Hom_{Aᵉ}(B•(A), M) ≅ C^•(A, M)` is natural in the bimodule `M`. -/
@[reassoc]
theorem linearYonedaObjMap_comp_hochschildBarCochainIso_hom (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    (hochschildBarComplex k A).linearYonedaObjMap k (ModuleCat.ofHom f) ≫
        (hochschildBarCochainIso k A N).hom =
      (hochschildBarCochainIso k A M).hom ≫ hochschildEnvelopingCochainMap f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A N n).hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Category.assoc, Category.assoc, hochschildEnvelopingCochainMap_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun
    (φ : (hochschildBarComplex k A).X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) ↦ ?_)
  have h := (hochschildBarComplex k A).linearYonedaObjMap_f_hom_apply k (ModuleCat.ofHom f) n φ
  exact (congrArg (fun ψ ↦ (hochschildBimoduleCochainComplexXIso k A N n).hom
      (((hochschildBarCochainIso k A N).hom.f n).hom ψ)) h).trans <|
    (hochschildBimoduleCochainComplexXIso_hochschildBarCochainIso_hom_f_apply n
      (φ ≫ ModuleCat.ofHom f)).trans <|
    (hochschildBarChainsHomEquiv_linearMap_comp f φ.hom).trans <|
      congrArg (f.restrictScalars k).compMultilinearMap
        (hochschildBimoduleCochainComplexXIso_hochschildBarCochainIso_hom_f_apply n φ).symm

/-! ### Relatively projective resolutions -/

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop

variable (r : (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeExactStructure.ProjectiveResolution)
  (e : r.Z 0 ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A)

variable (M) in
/-- **Invariance for relatively projective resolutions.** For a resolution `P` of `A` by relatively
projective `Aᵉ`-modules, the complex `Hom_{Aᵉ}(P, M)` is homotopy equivalent to the Hochschild
cochain complex `C^•(A, M)`, over every `k`. -/
noncomputable def hochschildCochainHomotopyEquiv :
    HomotopyEquiv (r.complex.linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M))
      (hochschildBimoduleCochainComplex k A M) :=
  ((hochschildBarHomotopyEquiv r e).symm.linearYonedaFunctorMap k
    (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).trans (.ofIso (hochschildBarCochainIso k A M))

/-- The homotopy equivalence `Hom_{Aᵉ}(P, M) ≃ C^•(A, M)` is precomposition with the comparison map
`B•(A) ⟶ P`, followed by the identification of the bimodule maps out of `B•(A)` with cochains. -/
theorem hochschildCochainHomotopyEquiv_hom :
    (hochschildCochainHomotopyEquiv M r e).hom =
      (ChainComplex.linearYonedaFunctor k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).map
        (hochschildBarHomotopyEquiv r e).inv.op ≫ (hochschildBarCochainIso k A M).hom :=
  congrArg (· ≫ (hochschildBarCochainIso k A M).hom)
    ((hochschildBarHomotopyEquiv r e).symm.linearYonedaFunctorMap_hom k _)

/-- The homotopy equivalence `Hom_{Aᵉ}(P, M) ≃ C^•(A, M)` is natural in the bimodule `M`. -/
@[reassoc]
theorem linearYonedaObjMap_comp_hochschildCochainHomotopyEquiv_hom (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    r.complex.linearYonedaObjMap k (ModuleCat.ofHom f) ≫
        (hochschildCochainHomotopyEquiv N r e).hom =
      (hochschildCochainHomotopyEquiv M r e).hom ≫ hochschildEnvelopingCochainMap f := by
  rw [hochschildCochainHomotopyEquiv_hom, hochschildCochainHomotopyEquiv_hom]
  -- The complexes `X.linearYonedaObj k M` are values of `ChainComplex.linearYonedaFunctor` by
  -- definition, so the steps are composed as terms.
  have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
    (hochschildBarHomotopyEquiv r e).inv (ModuleCat.ofHom f)
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (hochschildBarCochainIso k A N).hom) h).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (linearYonedaObjMap_comp_hochschildBarCochainIso_hom f)).trans
          (Category.assoc _ _ _).symm

variable (M) in
/-- The Hochschild cohomology of `A` with coefficients in `M` is the cohomology of
`Hom_{Aᵉ}(P, M)`, for every resolution `P` of `A` by relatively projective `Aᵉ`-modules. -/
noncomputable def hochschildBimoduleCohomologyIsoOfResolution (n : ℕ) :
    (r.complex.linearYonedaObj k (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).homology n ≅
      hochschildBimoduleCohomology k A M n :=
  (hochschildCochainHomotopyEquiv M r e).toHomologyIso n

end Complex

end TauCeti
