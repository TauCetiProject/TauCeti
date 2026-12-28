/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.TensorProduct.Enveloping
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor
public import TauCeti.RingTheory.HochschildHomology.Bar.Resolution
import TauCeti.LinearAlgebra.TensorProduct.Balanced.CancelBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Commutative

/-!
# Hochschild chains as the tensor product with the bar complex

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`, and
let `M` be an `A`-bimodule over `k`, regarded as a right `Aᵉ`-module by `m (a ⊗ op b) = b m a`.
The map

```text
m ⊗ (a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁) ↦ aₙ₊₁ m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ
```

is an isomorphism of chain complexes `M ⊗_{Aᵉ} B•(A) ≅ C•(A, M)` from the tensor product with the
bar complex to the Hochschild chain complex, over every `k` and with no hypothesis on `A`. It is
natural in `M`.

The right `Aᵉ`-module structure on `M` is `TauCeti.envelopingRightModule`, a local instance here.
It is given low priority so that it does not compete with the structure of the bar chains.

## Main definitions

* `TauCeti.hochschildBarChainsTensorEquiv`: the equivalence `M ⊗_{Aᵉ} Bₙ(A) ≃ Cₙ(A, M)`.
* `TauCeti.hochschildBarTensorComplex`: the complex `M ⊗_{Aᵉ} B•(A)`, the value at the bar complex
  of the functor `M ⊗_{Aᵉ} -`.
* `TauCeti.hochschildBarTensorIso`: the isomorphism of complexes `M ⊗_{Aᵉ} B•(A) ≅ C•(A, M)`.

## Main results

* `TauCeti.hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary`: the equivalences turn
  `M ⊗ b'` into the Hochschild boundary.
* `TauCeti.hochschildBarTensorIso_hom_naturality`: naturality in the bimodule.
* `TauCeti.isZero_hochschildHomology_succ_of_flat_tensor`: for `A` commutative, `HHₙ₊₁(A, P ⊗[k] V)`
  vanishes if `P` is flat over `Aᵉ`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX, §6.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

-- The right action `m (a ⊗ op b) = b m a` of the enveloping algebra on a bimodule.
attribute [local instance 10] envelopingRightModule
attribute [local instance] isScalarTower_envelopingRightModule

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

section Chains

private theorem refl_op_smul (e : A ⊗[k] Aᵐᵒᵖ) (m : M) :
    LinearEquiv.refl k M (op e • m) = op e • LinearEquiv.refl k M m :=
  rfl

private theorem restrictScalars_hochschildBarChainsEquiv_smul {n : ℕ} (e : A ⊗[k] Aᵐᵒᵖ)
    (x : hochschildBarChains k A n) :
    (hochschildBarChainsEquiv k A n).restrictScalars k (e • x) =
      e • (hochschildBarChainsEquiv k A n).restrictScalars k x :=
  (hochschildBarChainsEquiv k A n).map_smul e x

/-- **Hochschild chains are the tensor product with the bar chains**: the equivalence
`M ⊗_{Aᵉ} Bₙ(A) ≃ M ⊗ A^{⊗n}`, `m ⊗ (a₀ ⊗ ⋯ ⊗ aₙ₊₁) ↦ aₙ₊₁ m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
noncomputable def hochschildBarChainsTensorEquiv (n : ℕ) :
    BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M (hochschildBarChains k A n) ≃ₗ[k]
      hochschildChains k A M n :=
  (BalancedTensorProduct.congr (LinearEquiv.refl k M)
      ((hochschildBarChainsEquiv k A n).restrictScalars k) (refl_op_smul k A M)
      (restrictScalars_hochschildBarChainsEquiv_smul k A)).trans
    (BalancedTensorProduct.cancelBaseChange k (A ⊗[k] Aᵐᵒᵖ) M (⨂[k]^n A))

variable {k A M} {n : ℕ}

/-- The equivalence `M ⊗_{Aᵉ} Bₙ(A) ≃ M ⊗ A^{⊗n}` on pure tensors. -/
@[simp]
theorem hochschildBarChainsTensorEquiv_tmul (m : M) (a b : A) (x : ⨂[k]^n A) :
    hochschildBarChainsTensorEquiv k A M n
        (BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m (.of (a ⊗ₜ op b) ⊗ₜ x)) =
      (b • op a • m) ⊗ₜ x := by
  simp [hochschildBarChainsTensorEquiv]

/-- The inverse equivalence sends `m ⊗ x` to `m ⊗ (1 ⊗ x ⊗ 1)`. -/
@[simp]
theorem hochschildBarChainsTensorEquiv_symm_tmul (m : M) (x : ⨂[k]^n A) :
    (hochschildBarChainsTensorEquiv k A M n).symm (m ⊗ₜ x) =
      BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m (.of (1 ⊗ₜ op 1) ⊗ₜ x) := by
  rw [LinearEquiv.symm_apply_eq, hochschildBarChainsTensorEquiv_tmul, op_one, one_smul, one_smul]

/-- Tensoring the differential `b'` of the bar complex with `M` is the Hochschild boundary. -/
theorem hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary
    (z : BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M (hochschildBarChains k A (n + 1))) :
    hochschildBarChainsTensorEquiv k A M n
        (BalancedTensorProduct.lTensor k M (hochschildBarBoundary k A n) z) =
      hochschildBoundary k A M n (hochschildBarChainsTensorEquiv k A M (n + 1) z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht m x =>
    induction x using hochschildBarChains_induction with
    | add x y hx hy => simp only [BalancedTensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b v =>
      rw [BalancedTensorProduct.lTensor_tmul, hochschildBarBoundary_tmul_tprod,
        hochschildBarChainsTensorEquiv_tmul, hochschildBoundary_tmul_tprod]
      simp only [← BalancedTensorProduct.mk_apply, map_add, map_sum, map_zsmul]
      simp only [BalancedTensorProduct.mk_apply, hochschildBarChainsTensorEquiv_tmul]
      simp only [op_mul, mul_smul, smul_comm b (op (v 0))]

/-- The equivalences `M ⊗_{Aᵉ} Bₙ(A) ≃ Cₙ(A, M)` are natural in the bimodule `M`. -/
theorem hochschildBarChainsTensorEquiv_rTensor {N : Type u} [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] (f : M →ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] N)
    (z : BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M (hochschildBarChains k A n)) :
    hochschildBarChainsTensorEquiv k A N n
        (BalancedTensorProduct.rTensor k (hochschildBarChains k A n) f z) =
      (f.restrictScalars k).rTensor (⨂[k]^n A) (hochschildBarChainsTensorEquiv k A M n z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht m x =>
    induction x using hochschildBarChains_induction with
    | add x y hx hy => simp only [BalancedTensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b v =>
      rw [BalancedTensorProduct.rTensor_tmul, hochschildBarChainsTensorEquiv_tmul,
        hochschildBarChainsTensorEquiv_tmul, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply, LinearMap.map_smul_left_of_envelopingRightModule,
        LinearMap.map_smul_right_of_envelopingRightModule]

section Flat

/-! ### Flat coefficients

Over a commutative algebra `A` the enveloping algebra is commutative, and `⊗` without a subscript
denotes Mathlib's tensor product over it. -/

variable {k A P V M X X' X'' : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup P] [Module (A ⊗[k] Aᵐᵒᵖ) P] [Module k P] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) P]
  [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [Module (A ⊗[k] Aᵐᵒᵖ) M]
  [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) M] [IsCentralScalar (A ⊗[k] Aᵐᵒᵖ) M]
  [AddCommGroup X] [Module (A ⊗[k] Aᵐᵒᵖ) X] [Module k X] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X]
  [AddCommGroup X'] [Module (A ⊗[k] Aᵐᵒᵖ) X'] [Module k X'] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X']
  [AddCommGroup X''] [Module (A ⊗[k] Aᵐᵒᵖ) X''] [Module k X'']
  [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) X'']

variable (X) in
/-- The equivalence `P ⊗ (X ⊗[k] V) ≃ M ⊗ X` over the enveloping algebra, if `M` is `P ⊗[k] V`. -/
private noncomputable def extendEquiv (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) :
    P ⊗[A ⊗[k] Aᵐᵒᵖ] (X ⊗[k] V) ≃ₗ[k] BalancedTensorProduct k (A ⊗[k] Aᵐᵒᵖ) M X :=
  (((TensorProduct.AlgebraTensorModule.assoc k _ _ P X V).symm.trans
    (TensorProduct.AlgebraTensorModule.rightComm k _ _ P X V)).trans
      (TensorProduct.congr e (.refl _ X))).restrictScalars k |>.trans
    (BalancedTensorProduct.tensorProductEquiv k _ M X).symm

private theorem extendEquiv_lTensor (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M)
    (f : X →ₗ[A ⊗[k] Aᵐᵒᵖ] X') (x : P ⊗[A ⊗[k] Aᵐᵒᵖ] (X ⊗[k] V)) :
    BalancedTensorProduct.lTensor k M f (extendEquiv X e x) =
      extendEquiv X' e ((TensorProduct.AlgebraTensorModule.rTensor k V f).lTensor P x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x v => simp [extendEquiv]

/-- If `M` is `P ⊗[k] V` with `P` flat over the enveloping algebra, then `M ⊗ -` preserves every
exact sequence that stays exact after applying `- ⊗[k] V`. -/
private theorem exact_lTensor_of_flat [Module.Flat (A ⊗[k] Aᵐᵒᵖ) P]
    (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) {f : X →ₗ[A ⊗[k] Aᵐᵒᵖ] X'} {g : X' →ₗ[A ⊗[k] Aᵐᵒᵖ] X''}
    (h : Function.Exact ((f.restrictScalars k).rTensor V) ((g.restrictScalars k).rTensor V)) :
    Function.Exact (BalancedTensorProduct.lTensor k M f) (BalancedTensorProduct.lTensor k M g) := by
  -- The two forms of `f ⊗ V` are the same function
  -- (`TensorProduct.AlgebraTensorModule.coe_rTensor`).
  have h' : Function.Exact (TensorProduct.AlgebraTensorModule.rTensor k V f)
    (TensorProduct.AlgebraTensorModule.rTensor k V g) := h
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := extendEquiv X e)
    (e₂ := extendEquiv X' e) (e₃ := extendEquiv X'' e)
    (f₁₂ := ((TensorProduct.AlgebraTensorModule.rTensor k V f).lTensor P).restrictScalars k)
    (f₂₃ := ((TensorProduct.AlgebraTensorModule.rTensor k V g).lTensor P).restrictScalars k)
    (LinearMap.ext (extendEquiv_lTensor e f)) (LinearMap.ext (extendEquiv_lTensor e g))).2
      (Module.Flat.lTensor_exact P h')

/-- **Vanishing for flat coefficients**: let `A` be commutative, `P` a flat module over the
enveloping algebra and `V` any `k`-module. Then `HHₙ₊₁(A, M) = 0` for the bimodule `M = P ⊗[k] V`,
given here with an equivalence `e` over the enveloping algebra. For `P = Aᵉ` the bimodule is the one
extended from `V`. No flatness over `k` is needed, as the bar complex is contractible over `k`. -/
theorem isZero_hochschildHomology_succ_of_flat_tensor [Module.Flat (A ⊗[k] Aᵐᵒᵖ) P]
    (e : P ⊗[k] V ≃ₗ[A ⊗[k] Aᵐᵒᵖ] M) (n : ℕ) :
    Limits.IsZero (hochschildHomology k A M (n + 1)) := by
  have h := exact_lTensor_of_flat (X := hochschildBarChains k A (n + 2))
    (X' := hochschildBarChains k A (n + 1)) (X'' := hochschildBarChains k A n) e
    (f := hochschildBarBoundary k A (n + 1)) (g := hochschildBarBoundary k A n)
    (exact_rTensor_hochschildBarBoundary V n)
  exact isZero_hochschildHomology_succ_of_exact <| (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := hochschildBarChainsTensorEquiv k A M (n + 2))
    (e₂ := hochschildBarChainsTensorEquiv k A M (n + 1))
    (e₃ := hochschildBarChainsTensorEquiv k A M n)
    (LinearMap.ext fun x ↦ (hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary x).symm)
    (LinearMap.ext fun x ↦
      (hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary x).symm)).2 h

end Flat

end Chains

section Complex

/-- The complex `M ⊗_{Aᵉ} B•(A)`: the functor `M ⊗_{Aᵉ} -` applied to the bar complex. -/
noncomputable abbrev hochschildBarTensorComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj
    (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).mapHomologicalComplex (.down ℕ)).obj (hochschildBarComplex k A)

variable {k A M}

section Degree

variable {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ} {Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {n : ℕ}
  (e : X ≃ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] M) (e' : Y ≃ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A n)

/-- The isomorphism `M ⊗_{Aᵉ} Bₙ(A) ≅ Cₙ(A, M)`, for any objects of the module categories
identified with `M` and `Bₙ(A)`. -/
private noncomputable def tensorIsoX :
    BalancedTensorProduct.tensorObj k X Y ≅ ModuleCat.of k (hochschildChains k A M n) :=
  BalancedTensorProduct.tensorObjIsoOfLinearEquiv k e e' ≪≫
    (hochschildBarChainsTensorEquiv k A M n).toModuleIso

/-- Compatibility of `tensorIsoX` with the differentials. -/
private theorem tensorHom_comp_tensorIsoX_hom {Y' : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (e'' : Y' ≃ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A (n + 1)) (d : Y' ⟶ Y)
    (hd : ∀ y, e' (d y) = hochschildBarBoundary k A n (e'' y)) :
    BalancedTensorProduct.tensorHom k (𝟙 X) d ≫ (tensorIsoX e e').hom =
      (tensorIsoX e e'').hom ≫ ModuleCat.ofHom (hochschildBoundary k A M n) := by
  simp only [tensorIsoX, Iso.trans_hom, Category.assoc]
  rw [BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality_assoc k e e'' e e'
    (f := .id) (f' := hochschildBarBoundary k A n) (fun _ ↦ rfl) hd]
  refine congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
  exact (congrArg (hochschildBarChainsTensorEquiv k A M n) (DFunLike.congr_fun
    (BalancedTensorProduct.lTensor_eq_map (hochschildBarBoundary k A n)) z).symm).trans
      (hochschildBarChainsTensorEquiv_lTensor_hochschildBarBoundary z)

variable {N : Type u} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- Naturality of `tensorIsoX` in the bimodule. -/
private theorem tensorHom_comp_tensorIsoX_hom_left {X' : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ}
    (e'' : X' ≃ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] N) (g : X ⟶ X') (f : M →ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] N)
    (hg : ∀ x, e'' (g x) = f (e x)) :
    BalancedTensorProduct.tensorHom k g (𝟙 Y) ≫ (tensorIsoX e'' e').hom =
      (tensorIsoX e e').hom ≫ ModuleCat.ofHom ((f.restrictScalars k).rTensor (⨂[k]^n A)) := by
  simp only [tensorIsoX, Iso.trans_hom, Category.assoc]
  rw [BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality_assoc k e e' e'' e'
    (f' := .id) hg (fun _ ↦ rfl)]
  refine congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
  exact (congrArg (hochschildBarChainsTensorEquiv k A N n) (DFunLike.congr_fun
    (BalancedTensorProduct.rTensor_eq_map f) z).symm).trans
      (hochschildBarChainsTensorEquiv_rTensor f z)

end Degree

variable (k A M)

/-- **The Hochschild chain complex is the tensor product with the bar complex over the enveloping
algebra**: `M ⊗_{Aᵉ} B•(A) ≅ C•(A, M)`, by
`m ⊗ (a₀ ⊗ ⋯ ⊗ aₙ₊₁) ↦ aₙ₊₁ m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
noncomputable def hochschildBarTensorIso :
    hochschildBarTensorComplex k A M ≅ hochschildChainComplex k A M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ tensorIsoX (.refl _ M) (.refl _ (hochschildBarChains k A n))) (by
      rintro _ n rfl
      rw [hochschildChainComplex_d]
      -- The differential of `M ⊗_{Aᵉ} B•(A)` is `M ⊗ d` by definition, and its terms are the
      -- balanced tensor products with the bar chains by `hochschildBarComplex_X`, which holds by
      -- definition.
      exact (tensorHom_comp_tensorIsoX_hom (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
        (Y := (hochschildBarComplex k A).X n) (Y' := (hochschildBarComplex k A).X (n + 1))
        (.refl _ M) (.refl _ (hochschildBarChains k A n))
        (.refl _ (hochschildBarChains k A (n + 1))) ((hochschildBarComplex k A).d (n + 1) n)
          fun y ↦ congr($(hochschildBarComplex_d k A n).hom y)).symm)

variable {k A M}

/-- In degree `n`, the isomorphism `M ⊗_{Aᵉ} B•(A) ≅ C•(A, M)` is
`TauCeti.hochschildBarChainsTensorEquiv`, up to the identification of the `k`-module structures
through `Aᵉ` with the given ones. -/
theorem hochschildBarTensorIso_hom_f (n : ℕ) :
    (hochschildBarTensorIso k A M).hom.f n =
      (BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
        (Y := (hochschildBarComplex k A).X n) (N := hochschildBarChains k A n) (.refl _ M)
        (LinearEquiv.refl (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n))).hom ≫
          ModuleCat.ofHom (hochschildBarChainsTensorEquiv k A M n).toLinearMap :=
  (rfl)

variable {N : Type u} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- The isomorphism `M ⊗_{Aᵉ} B•(A) ≅ C•(A, M)` is natural in the bimodule `M`. -/
@[reassoc]
theorem hochschildBarTensorIso_hom_naturality (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) :
    (NatTrans.mapHomologicalComplex ((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).map
        (ModuleCat.ofHom (envelopingRightHom f hl hr))) (.down ℕ)).app (hochschildBarComplex k A) ≫
        (hochschildBarTensorIso k A N).hom =
      (hochschildBarTensorIso k A M).hom ≫
        hochschildChainComplexMap (AlgHom.id k A) f hl hr := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  have h : (hochschildChainComplexMap (AlgHom.id k A) f hl hr).f n =
      ModuleCat.ofHom (((envelopingRightHom f hl hr).restrictScalars k).rTensor (⨂[k]^n A)) :=
    ModuleCat.hom_ext ((hochschildChainComplexMap_id_f_hom f hl hr n).trans
      (congrArg (LinearMap.rTensor (⨂[k]^n A))
        (restrictScalars_envelopingRightHom f hl hr).symm))
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h]
  exact tensorHom_comp_tensorIsoX_hom_left (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
    (X' := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ N) (Y := (hochschildBarComplex k A).X n) (.refl _ M)
    (.refl _ (hochschildBarChains k A n)) (.refl _ N)
    (ModuleCat.ofHom (envelopingRightHom f hl hr)) (envelopingRightHom f hl hr) fun _ ↦ rfl

end Complex

end TauCeti
