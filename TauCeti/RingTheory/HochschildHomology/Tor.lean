/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.RingTheory.Flat.Balanced.Dimension
public import TauCeti.RingTheory.HochschildHomology.Bar.Tensor
import TauCeti.LinearAlgebra.PiTensorProduct.Flat
import TauCeti.RingTheory.Flat.Balanced.BaseChange
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Homology
import TauCeti.RingTheory.Flat.Balanced.Resolution

/-!
# Hochschild homology as `Tor` over the enveloping algebra

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`, and
let `M` be an `A`-bimodule over `k`, regarded as a right `Aᵉ`-module by `m (a ⊗ op b) = b m a`. If
`A` is flat over `k`, then

`HHₙ(A, M) ≅ Torₙ^{Aᵉ}(M, A)`

(`TauCeti.hochschildHomologyIsoBalancedTor`), as `k`-modules, naturally in `M`. Indeed, the terms
`Bₙ(A) ≅ Aᵉ ⊗[k] A^{⊗n}` of the bar complex are then flat over `Aᵉ`, so `Torₙ^{Aᵉ}(M, A)` is the
homology of `M ⊗_{Aᵉ} B•(A)`, which is the Hochschild chain complex by
`TauCeti.hochschildBarTensorIso`.

The flatness hypothesis is needed: without it the left side is the `Tor` relative to `k`.

The `Aᵉ`-module structures `TauCeti.envelopingRightModule` on `M` and `instModuleTensorProductMop`
on `A` are local instances here, and a file that uses the results has to enable both.

## Main definitions

* `TauCeti.hochschildHomologyIsoBalancedTor`: the isomorphism `HHₙ(A, M) ≅ Torₙ^{Aᵉ}(M, A)`.
* `TauCeti.balancedTorZeroEnvelopingIso`: the isomorphism `Tor₀^{Aᵉ}(M, A) ≅ M / [A, M]`, with no
  flatness hypothesis.

## Main results

* `TauCeti.balancedFlat_hochschildBarChains`: if `A` is flat over `k`, the terms of the bar complex
  are flat over the enveloping algebra.
* `TauCeti.hochschildHomologyIsoBalancedTor_inv`: the isomorphism computed on any projective
  resolution of `A` over the enveloping algebra.
* `TauCeti.hochschildHomologyIsoBalancedTor_hom_naturality`: naturality in the bimodule.
* `TauCeti.homologyπ_hochschildHomologyIsoBalancedTor_hom_balancedTorZeroEnvelopingIso_hom`: in
  degree zero, the isomorphism followed by `Tor₀^{Aᵉ}(M, A) ≅ M / [A, M]` sends the class
  of `m` to `[m]`.
* `TauCeti.isZero_hochschildHomology_of_hasFlatDimensionLT`: Hochschild homology vanishes from the
  flat dimension of `A` over the enveloping algebra on.
* `TauCeti.isZero_hochschildHomology_succ_of_balancedFlat`: Hochschild homology with coefficients in
  a bimodule that is flat over the enveloping algebra vanishes in positive degrees.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX, §6.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* J.-L. Loday, *Cyclic Homology*, §1.1.
* V. Ginzburg, *Lectures on noncommutative geometry*, §5.1.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

-- The two structures over the enveloping algebra used in `M ⊗_{Aᵉ} A`: `(a ⊗ op b) x = a x b`
-- on `A` and `m (a ⊗ op b) = b m a` on `M`.
attribute [local instance 10] envelopingRightModule
attribute [local instance] isScalarTower_envelopingRightModule instModuleTensorProductMop
  Algebra.TensorProduct.isScalarTower_enveloping_self

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- If `A` is flat over `k`, the terms of the bar complex are flat over the enveloping algebra. -/
instance balancedFlat_hochschildBarChains [Module.Flat k A] (n : ℕ) :
    Module.BalancedFlat (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n) :=
  .of_linearEquiv (M := (A ⊗[k] Aᵐᵒᵖ) ⊗[k] ⨂[k]^n A) (hochschildBarChainsEquiv k A n)

private theorem balancedFlat_hochschildBarComplex_X [Module.Flat k A] (n : ℕ) :
    Module.BalancedFlat (A ⊗[k] Aᵐᵒᵖ) ((hochschildBarComplex k A).X n) :=
  -- The terms are the modules of bar chains by `hochschildBarComplex_X`, which holds by definition.
  balancedFlat_hochschildBarChains k A n

/-- **Hochschild homology is `Tor` over the enveloping algebra.** If `A` is flat over `k`, then
`HHₙ(A, M) ≅ Torₙ^{Aᵉ}(M, A)` for every `A`-bimodule `M` over `k`. -/
noncomputable def hochschildHomologyIsoBalancedTor [Module.Flat k A] (n : ℕ) :
    hochschildHomology k A M n ≅
      ((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) n).obj (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).obj
        (.of (A ⊗[k] Aᵐᵒᵖ) A) :=
  (HomologicalComplex.homologyMapIso (hochschildBarTensorIso k A M) n).symm ≪≫
    (balancedTorIsoOfFlatResolution k (hochschildBarπ k A)
      (balancedFlat_hochschildBarComplex_X k A) (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M) n).symm

variable {k A M} [Module.Flat k A]

/-- The isomorphism `HHₙ(A, M) ≅ Torₙ^{Aᵉ}(M, A)` computed on any projective resolution `P` of `A`
over the enveloping algebra, through any comparison map `φ` from `P` to the bar complex. -/
theorem hochschildHomologyIsoBalancedTor_inv
    (P : ProjectiveResolution (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A))
    (φ : P.complex ⟶ hochschildBarComplex k A) (hφ : φ ≫ hochschildBarπ k A = P.π) (n : ℕ) :
    (hochschildHomologyIsoBalancedTor k A M n).inv =
      (P.isoLeftDerivedObj ((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj
          (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)) n).hom ≫
        HomologicalComplex.homologyMap
          (((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj
            (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).mapHomologicalComplex _ |>.map φ) n ≫
        HomologicalComplex.homologyMap (hochschildBarTensorIso k A M).hom n := by
  simp only [hochschildHomologyIsoBalancedTor, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_hom]
  rw [balancedTorIsoOfFlatResolution_hom k (hochschildBarπ k A) _ P φ hφ]
  exact Category.assoc _ _ _

section Naturality

variable {N : Type u} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- The isomorphism `HHₙ(A, M) ≅ Torₙ^{Aᵉ}(M, A)` is natural in the bimodule `M`. -/
@[reassoc]
theorem hochschildHomologyIsoBalancedTor_hom_naturality (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    ModuleCat.ofHom (hochschildHomologyMap (AlgHom.id k A) f hl hr n) ≫
        (hochschildHomologyIsoBalancedTor k A N n).hom =
      (hochschildHomologyIsoBalancedTor k A M n).hom ≫
        ((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) n).map
          (ModuleCat.ofHom (envelopingRightHom f hl hr))).app (.of (A ⊗[k] Aᵐᵒᵖ) A) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  simp only [hochschildHomologyIsoBalancedTor, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  rw [balancedTorIsoOfFlatResolution_hom_naturality_left_assoc,
    ← HomologicalComplex.homologyMap_comp,
    hochschildBarTensorIso_hom_naturality, HomologicalComplex.homologyMap_comp]
  exact congrArg (_ ≫ _ ≫ ·)
    (congrArg ModuleCat.ofHom (hochschildHomologyMap_def (AlgHom.id k A) f hl hr n))

end Naturality

section DegreeZero

omit [Module.Flat k A]

variable (k A M) in
/-- `Tor₀^{Aᵉ}(M, A) ≅ M ⊗_{Aᵉ} A ≅ M / [A, M]`, for every algebra `A` and `A`-bimodule `M`. -/
noncomputable def balancedTorZeroEnvelopingIso :
    ((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) 0).obj (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).obj (.of (A ⊗[k] Aᵐᵒᵖ) A) ≅
      ModuleCat.of k (M ⧸ bimoduleCommutator k A M) :=
  ((asIso (fromBalancedTorZero k (A ⊗[k] Aᵐᵒᵖ))).app _).app _ ≪≫
    BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
      (Y := .of (A ⊗[k] Aᵐᵒᵖ) A) (.refl _ M) (.refl _ A) ≪≫
    (balancedTensorEnvelopingEquiv k A M).toModuleIso

/-- The isomorphism `Tor₀^{Aᵉ}(M, A) ≅ M / [A, M]` is the canonical map to `M ⊗_{Aᵉ} A` followed by
`TauCeti.balancedTensorEnvelopingEquiv`. -/
theorem balancedTorZeroEnvelopingIso_hom :
    (balancedTorZeroEnvelopingIso k A M).hom =
      ((fromBalancedTorZero k (A ⊗[k] Aᵐᵒᵖ)).app (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).app
          (.of (A ⊗[k] Aᵐᵒᵖ) A) ≫
        (BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
          (Y := .of (A ⊗[k] Aᵐᵒᵖ) A) (.refl _ M) (.refl _ A)).hom ≫
        ModuleCat.ofHom (balancedTensorEnvelopingEquiv k A M).toLinearMap :=
  (rfl)

/-- On `M ⊗_{Aᵉ} B₀(A)`, the map to `M / [A, M]` through the augmentation `B₀(A) → A` agrees with
the one through `C₀(A, M) ≃ M`. -/
private theorem balancedTensorEnvelopingEquiv_tmul_hochschildBarAugmentation (m : M)
    (x : hochschildBarChains k A 0) :
    balancedTensorEnvelopingEquiv k A M
        (BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m (hochschildBarAugmentation k A x)) =
      (bimoduleCommutator k A M).mkQ (hochschildChainsZeroEquiv k A M
        (hochschildBarChainsTensorEquiv k A M 0
          (BalancedTensorProduct.tmul k (A ⊗[k] Aᵐᵒᵖ) m x))) := by
  induction x using hochschildBarChains_induction with
  | add x y hx hy => simp only [BalancedTensorProduct.tmul_add, map_add, hx, hy]
  | tmul a b v =>
    rw [hochschildBarAugmentation_tmul_tprod, balancedTensorEnvelopingEquiv_tmul,
      hochschildBarChainsTensorEquiv_tmul, hochschildChainsZeroEquiv_tmul_tprod, op_mul, mul_smul,
      Submodule.mkQ_apply, mk_op_smul_eq_mk_smul]

private theorem tensorHom_comp_balancedTensorEnvelopingEquiv
    {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ} {Y Y' : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (e : X ≃ₗ[(A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ] M) (e' : Y ≃ₗ[A ⊗[k] Aᵐᵒᵖ] A)
    (e'' : Y' ≃ₗ[A ⊗[k] Aᵐᵒᵖ] hochschildBarChains k A 0) (g : Y' ⟶ Y)
    (hg : ∀ y, e' (g y) = hochschildBarAugmentation k A (e'' y)) :
    BalancedTensorProduct.tensorHom k (𝟙 X) g ≫
        (BalancedTensorProduct.tensorObjIsoOfLinearEquiv k e e').hom ≫
          ModuleCat.ofHom (balancedTensorEnvelopingEquiv k A M).toLinearMap =
      ((BalancedTensorProduct.tensorObjIsoOfLinearEquiv k e e'').hom ≫
        ModuleCat.ofHom (hochschildBarChainsTensorEquiv k A M 0).toLinearMap) ≫
          ModuleCat.ofHom ((bimoduleCommutator k A M).mkQ ∘ₗ
            (hochschildChainsZeroEquiv k A M).toLinearMap) := by
  rw [BalancedTensorProduct.tensorObjIsoOfLinearEquiv_hom_naturality_assoc k e e'' e e'
    (f := .id) (f' := hochschildBarAugmentation k A) (fun _ ↦ rfl) hg, Category.assoc]
  refine congrArg (_ ≫ ·) (ModuleCat.hom_ext (BalancedTensorProduct.hom_ext fun m x ↦ ?_))
  exact (congrArg (balancedTensorEnvelopingEquiv k A M)
    (BalancedTensorProduct.map_tmul _ _ _ _ m x)).trans
      (balancedTensorEnvelopingEquiv_tmul_hochschildBarAugmentation m x)

end DegreeZero

/-- **Degree-zero normalization.** The isomorphism `HH₀(A, M) ≅ Tor₀^{Aᵉ}(M, A)` followed by
`Tor₀^{Aᵉ}(M, A) ≅ M / [A, M]` sends the class of the cycle `m` to `[m]`. -/
@[reassoc]
theorem homologyπ_hochschildHomologyIsoBalancedTor_hom_balancedTorZeroEnvelopingIso_hom :
    (hochschildChainComplex k A M).homologyπ 0 ≫ (hochschildHomologyIsoBalancedTor k A M 0).hom ≫
        (balancedTorZeroEnvelopingIso k A M).hom =
      (hochschildChainComplex k A M).iCycles 0 ≫
        ModuleCat.ofHom ((bimoduleCommutator k A M).mkQ ∘ₗ
          (hochschildChainsZeroEquiv k A M).toLinearMap) := by
  let c := hochschildBarTensorIso k A M
  have h := homologyπ_balancedTorIsoOfFlatResolution_inv_fromBalancedTorZero k
    (hochschildBarπ k A) (balancedFlat_hochschildBarComplex_X k A) (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
  have key : ((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj
        (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)).map ((hochschildBarπ k A).f 0) ≫
      (BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
        (Y := .of (A ⊗[k] Aᵐᵒᵖ) A) (.refl _ M) (.refl _ A)).hom ≫
      ModuleCat.ofHom (balancedTensorEnvelopingEquiv k A M).toLinearMap =
      c.hom.f 0 ≫ ModuleCat.ofHom ((bimoduleCommutator k A M).mkQ ∘ₗ
        (hochschildChainsZeroEquiv k A M).toLinearMap) :=
    -- `c.hom.f 0` is the comparison of tensor products by `hochschildBarTensorIso_hom_f`.
    (tensorHom_comp_balancedTensorEnvelopingEquiv (X := .of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
      (Y := .of (A ⊗[k] Aᵐᵒᵖ) A) (Y' := (hochschildBarComplex k A).X 0) (.refl _ M) (.refl _ A)
      (.refl _ (hochschildBarChains k A 0)) ((hochschildBarπ k A).f 0)
      fun y ↦ hochschildBarπ_f_zero_hom_apply k A y).trans
        (congrArg (· ≫ _) (hochschildBarTensorIso_hom_f 0).symm)
  rw [balancedTorZeroEnvelopingIso_hom]
  simp only [hochschildHomologyIsoBalancedTor, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_inv, Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% h,
    HomologicalComplex.cyclesMap_i_assoc]
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg (c.inv.f 0 ≫ ·) key).trans
    (Iso.inv_hom_id_assoc ((HomologicalComplex.eval _ _ 0).mapIso c) _)

/-- If `A` is flat over `k` and has flat dimension `< d` over its enveloping algebra, then
`HHₙ(A, M)` vanishes for `n ≥ d` and every bimodule `M`. -/
theorem isZero_hochschildHomology_of_hasFlatDimensionLT {d : ℕ}
    [HasFlatDimensionLT (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) d] {n : ℕ} (h : d ≤ n) :
    Limits.IsZero (hochschildHomology k A M n) :=
  (HasFlatDimensionLT.isZero_balancedTor k h _).of_iso (hochschildHomologyIsoBalancedTor k A M n)

omit [Module.Flat k A] in
/-- If the bimodule `M` is flat as a right module over the enveloping algebra, then `HHₙ₊₁(A, M)`
vanishes for every `n`. Here `A` need not be flat over `k`: the bar complex is always a resolution
of `A`, and `M ⊗_{Aᵉ} -` is exact. -/
theorem isZero_hochschildHomology_succ_of_balancedFlat
    [Module.BalancedFlat (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M] (n : ℕ) :
    Limits.IsZero (hochschildHomology k A M (n + 1)) := by
  let F := (BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ M)
  have : F.PreservesHomology := BalancedTensorProduct.preservesHomology_functor_obj k _
  have h : (hochschildBarComplex k A).ExactAt (n + 1) :=
    (quasiIsoAt_iff_exactAt' (hochschildBarπ k A) (n + 1)
      (HomologicalComplex.exactAt_single_obj _ _ _ _ n.succ_ne_zero)).1 inferInstance
  exact ((h.map F).isZero_homology).of_iso
    (HomologicalComplex.homologyMapIso (hochschildBarTensorIso k A M) (n + 1)).symm

end TauCeti
