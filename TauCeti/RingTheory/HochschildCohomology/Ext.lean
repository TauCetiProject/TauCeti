/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.RingTheory.HochschildCohomology.Bar

/-!
# Hochschild cohomology as Ext over the enveloping algebra

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`, and
let `M` be an `A`-bimodule over `k`, that is, an `Aᵉ`-module by `(a ⊗ op b) • m = a • op b • m`. If
`A` is projective as a `k`-module, the bar resolution `B•(A)` is a resolution of `A` by projective
`Aᵉ`-modules, and there are `k`-linear isomorphisms

`HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)`,

natural in `M`. The class of a cocycle `f` goes to the class
`CategoryTheory.ProjectiveResolution.extMk` of the corresponding bimodule map
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁ ↦ a₀ f(a₁, …, aₙ) aₙ₊₁` out of `Bₙ(A)`, with no sign.

In degree zero, the cocycles are the central elements `m` of the bimodule, the bimodule maps
`A → M` are the maps `a ↦ a m` for these `m`, and the isomorphism above is this bijection. In degree
one, a derivation `D : A → M` goes to the class of `a₀ ⊗ a₁ ⊗ a₂ ↦ a₀ D(a₁) a₂`.

## Main definitions

* `TauCeti.hochschildBimoduleCocyclesZeroEquivHom`: the centre of a bimodule is the module of
  bimodule maps `A → M`, for every algebra `A`.
* `TauCeti.hochschildBarResolutionHomEquiv`: the bijection between the cochains `Cⁿ(A, M)` and the
  morphisms from the `n`th term of the bar resolution to `M`.
* `TauCeti.hochschildBimoduleCohomologyExtEquiv`: the isomorphism `HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)`.

## Main results

* `TauCeti.hochschildBimoduleCohomologyExtEquiv_mk`: its value on the class of a cocycle.
* `TauCeti.hochschildBimoduleCohomologyExtEquiv_naturality`: naturality in the bimodule.
* `TauCeti.hochschildBimoduleCohomologyExtEquiv_zero_mk`: in degree zero it is
  `TauCeti.hochschildBimoduleCocyclesZeroEquivHom`.
* `TauCeti.hochschildBarResolutionHomEquiv_ofSubsingleton_apply`: in degree one, the map out of the
  bar resolution that corresponds to `D : A → M`.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, §5.2.
* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Transactions of the American Mathematical Society **102** (1962), §4.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* H. Cartan, S. Eilenberg, *Homological Algebra*, Chapter IX.
-/

public section

open CategoryTheory CategoryTheory.Abelian MulOpposite PiTensorProduct
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti

universe w u

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule, and its
-- action `(a ⊗ op b) • c = a * c * b` on `A`.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module instModuleTensorProductMop

section Center

variable (k A : Type u) (M : Type*) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- **The centre of a bimodule as bimodule maps out of the algebra**, `Mᴬ ≃ Hom_{Aᵉ}(A, M)`. The
centre is the module of Hochschild cocycles in degree zero; a central element `m` corresponds to the
bimodule map `a ↦ a m`, and a bimodule map to its value at `1`. -/
noncomputable def hochschildBimoduleCocyclesZeroEquivHom :
    hochschildBimoduleCocycles k A M 0 ≃ₗ[k] (A →ₗ[A ⊗[k] Aᵐᵒᵖ] M) where
  toFun ψ :=
    { toFun := fun a ↦ a • ψ.val 0
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun e a ↦ by
        have hψ := (mem_hochschildBimoduleCocycles_zero_iff ψ.val).1 ψ.property
        induction e using TensorProduct.inductionOn with
        | tmul c d =>
          obtain ⟨d, rfl⟩ := op_surjective d
          simp only [TensorProduct.Algebra.smul_def, RingHom.id_apply, smul_eq_mul, op_smul_eq_mul,
            mul_smul]
          rw [hψ d, smul_comm a (op d)]
        | add e f he hf => simp only [add_smul, he, hf, RingHom.id_apply] }
  map_add' ψ φ := LinearMap.ext fun a ↦ smul_add a _ _
  map_smul' c ψ := LinearMap.ext fun a ↦ smul_comm a c _
  invFun g := ⟨.constOfIsEmpty (RingHom.id k) (fun _ : Fin 0 ↦ A) (g 1),
    (mem_hochschildBimoduleCocycles_zero_iff _).2 fun a ↦ by
      have h₁ := g.map_smul (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) 1
      have h₂ := g.map_smul ((1 : A) ⊗ₜ[k] op a) 1
      simp only [TensorProduct.Algebra.smul_def, one_smul, smul_eq_mul, mul_one, op_smul_eq_mul,
        one_mul] at h₁ h₂
      simpa using h₁.symm.trans h₂⟩
  left_inv ψ := Subtype.ext <| MultilinearMap.ext fun v ↦ by
    simp [Subsingleton.elim v 0]
  right_inv g := LinearMap.ext fun a ↦ by
    have h₁ := g.map_smul (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) 1
    simpa [TensorProduct.Algebra.smul_def] using h₁.symm

variable {k A M}

/-- The bimodule map attached to a central element `m` is `a ↦ a m`. -/
@[simp]
theorem hochschildBimoduleCocyclesZeroEquivHom_apply (ψ : hochschildBimoduleCocycles k A M 0)
    (a : A) : hochschildBimoduleCocyclesZeroEquivHom k A M ψ a = a • ψ.val 0 :=
  (rfl)

/-- The central element attached to a bimodule map is its value at `1`. -/
@[simp]
theorem hochschildBimoduleCocyclesZeroEquivHom_symm_apply (g : A →ₗ[A ⊗[k] Aᵐᵒᵖ] M)
    (v : Fin 0 → A) :
    ((hochschildBimoduleCocyclesZeroEquivHom k A M).symm g).val v = g 1 :=
  (rfl)

end Center

section Ext

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [Module.Projective k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The bijection between the Hochschild cochains `Cⁿ(A, M)` and the morphisms of `Aᵉ`-modules from
the `n`th term of the bar resolution of `A` to `M`, sending `f` to
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁ ↦ a₀ f(a₁, …, aₙ) aₙ₊₁`. It is
`TauCeti.hochschildBarChainsHomEquiv` read in the category of `Aᵉ`-modules. -/
noncomputable def hochschildBarResolutionHomEquiv (n : ℕ) :
    ((Fin n → A) →ₘₗ[k] M) ≃+
      ((hochschildBarResolution k A).complex.X n ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) :=
  (hochschildBarChainsHomEquiv k A M n).symm.toAddEquiv.trans
    (ModuleCat.homAddEquiv (M := ModuleCat.of _ (hochschildBarChains k A n))
      (N := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M)).symm

variable {k A M} {n : ℕ}

/-- The morphism out of the bar resolution attached to a cochain is the bimodule map out of the bar
chains attached to it. -/
theorem hochschildBarResolutionHomEquiv_apply (f : (Fin n → A) →ₘₗ[k] M) :
    hochschildBarResolutionHomEquiv k A M n f =
      ModuleCat.ofHom ((hochschildBarChainsHomEquiv k A M n).symm f) :=
  (rfl)

/-- The value of the morphism attached to a cochain `f` on a tensor with outer factors `a` and `b`
is `a f(v) b`. -/
theorem hochschildBarResolutionHomEquiv_hom_tmul_tprod (f : (Fin n → A) →ₘₗ[k] M) (a b : A)
    (v : Fin n → A) :
    (hochschildBarResolutionHomEquiv k A M n f).hom
        (.of (a ⊗ₜ op b) ⊗ₜ tprod k v : hochschildBarChains k A n) = a • op b • f v :=
  hochschildBarChainsHomEquiv_symm_tmul_tprod f a b v

/-- In degree one, the morphism attached to a linear map `D : A → M` is
`a ⊗ d ⊗ b ↦ a D(d) b`. By `TauCeti.hochschildBimoduleCohomologyExtEquiv_mk` its class in `Ext¹` is
the image of the class of `D`, when `D` is a derivation. -/
theorem hochschildBarResolutionHomEquiv_ofSubsingleton_apply (D : A →ₗ[k] M) (a d b : A) :
    (hochschildBarResolutionHomEquiv k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M (0 : Fin 1) D)).hom
        (.of (a ⊗ₜ op b) ⊗ₜ tprod k (fun _ ↦ d) : hochschildBarChains k A 1) = a • op b • D d :=
  hochschildBarResolutionHomEquiv_hom_tmul_tprod _ a b _

/-- The differential of the bar resolution corresponds to the Hochschild coboundary, with no
sign. -/
theorem d_comp_hochschildBarResolutionHomEquiv (f : (Fin n → A) →ₘₗ[k] M) :
    (hochschildBarResolution k A).complex.d (n + 1) n ≫ hochschildBarResolutionHomEquiv k A M n f =
      hochschildBarResolutionHomEquiv k A M (n + 1) (hochschildBimoduleCoboundary k A M n f) := by
  rw [hochschildBarResolutionHomEquiv_apply, hochschildBarResolutionHomEquiv_apply]
  refine ModuleCat.hom_ext ((hochschildBarChainsHomEquiv k A M (n + 1)).injective ?_)
  refine .trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  refine .trans ?_ ((hochschildBarChainsHomEquiv_comp_hochschildBarBoundary _).trans <|
    congrArg _ (LinearEquiv.apply_symm_apply _ f))
  exact congrArg (fun d : (hochschildBarComplex k A).X (n + 1) ⟶ (hochschildBarComplex k A).X n ↦
    hochschildBarChainsHomEquiv k A M (n + 1)
      ((hochschildBarChainsHomEquiv k A M n).symm f ∘ₗ d.hom)) (hochschildBarComplex_d k A n)

/-- The bijection between cochains and morphisms out of the bar resolution is natural in the
bimodule. -/
theorem hochschildBarResolutionHomEquiv_comp_ofHom {N : Type u} [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] (g : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (f : (Fin n → A) →ₘₗ[k] M) :
    hochschildBarResolutionHomEquiv k A M n f ≫ ModuleCat.ofHom g =
      hochschildBarResolutionHomEquiv k A N n ((g.restrictScalars k).compMultilinearMap f) := by
  refine ModuleCat.hom_ext ((hochschildBarChainsHomEquiv k A N n).injective ?_)
  refine .trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  exact (hochschildBarChainsHomEquiv_linearMap_comp g _).trans <|
    congrArg _ (LinearEquiv.apply_symm_apply _ f)

/-- The morphism out of the bar resolution attached to a Hochschild cocycle is a cocycle. -/
theorem d_comp_hochschildBarResolutionHomEquiv_eq_zero (ψ : hochschildBimoduleCocycles k A M n) :
    (hochschildBarResolution k A).complex.d (n + 1) n ≫
      hochschildBarResolutionHomEquiv k A M n ψ = 0 := by
  rw [d_comp_hochschildBarResolutionHomEquiv,
    (mem_hochschildBimoduleCocycles_iff ..).1 ψ.property, map_zero]

omit [Module.Projective k A] in
/-- The bimodule map out of `B₀(A)` attached to a central element is the augmentation `B₀(A) → A`
followed by the map `A → M` attached to this element. -/
private theorem hochschildBarChainsHomEquiv_symm_zero (ψ : hochschildBimoduleCocycles k A M 0) :
    (hochschildBarChainsHomEquiv k A M 0).symm ψ.val =
      (hochschildBimoduleCocyclesZeroEquivHom k A M ψ) ∘ₗ hochschildBarAugmentation k A := by
  refine (LinearEquiv.symm_apply_eq _).2 (MultilinearMap.ext fun v ↦ ?_)
  rw [hochschildBarChainsHomEquiv_apply, LinearMap.comp_apply, hochschildBarAugmentation_tmul_tprod,
    hochschildBimoduleCocyclesZeroEquivHom_apply, mul_one, one_smul, Subsingleton.elim v 0]

variable [HasExt.{w} (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))]

variable (k A M n) in
/-- The class in `Extⁿ` of a Hochschild cocycle, through the bar resolution. -/
private noncomputable def cocycleExt : hochschildBimoduleCocycles k A M n →ₗ[k]
    Ext.{w} (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) n where
  toFun ψ := (hochschildBarResolution k A).extMk (hochschildBarResolutionHomEquiv k A M n ψ)
    (n + 1) rfl (d_comp_hochschildBarResolutionHomEquiv_eq_zero ψ)
  map_add' ψ φ := by
    rw [ProjectiveResolution.add_extMk]
    simp only [Submodule.coe_add, map_add]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ProjectiveResolution.smul_extMk]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (LinearMap.congr_fun
      (map_smul (hochschildBarChainsHomEquiv k A M n).symm c ψ.val) x).trans ?_
    exact (IsScalarTower.algebraMap_smul (A ⊗[k] Aᵐᵒᵖ) c _).symm

private theorem cocycleExt_eq_zero_iff (ψ : hochschildBimoduleCocycles k A M n) :
    cocycleExt.{w} k A M n ψ = 0 ↔ ψ.val ∈ hochschildBimoduleCoboundaries k A M n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot]
    exact ((hochschildBarResolution k A).extMk_eq_zero_iff_eq_zero _ 1 rfl
      (d_comp_hochschildBarResolutionHomEquiv_eq_zero ψ)).trans
      (map_eq_zero_iff _ (AddEquiv.injective _))
  | succ n =>
    rw [mem_hochschildBimoduleCoboundaries_succ_iff]
    refine ((hochschildBarResolution k A).extMk_eq_zero_iff _ (n + 2) rfl
      (d_comp_hochschildBarResolutionHomEquiv_eq_zero ψ) n rfl).trans ?_
    refine (hochschildBarResolutionHomEquiv k A M n).surjective.exists.trans
      (exists_congr fun f ↦ ?_)
    rw [d_comp_hochschildBarResolutionHomEquiv, EmbeddingLike.apply_eq_iff_eq]

private theorem cocycleExt_surjective : Function.Surjective (cocycleExt.{w} k A M n) := by
  intro α
  obtain ⟨φ, hφ, rfl⟩ := (hochschildBarResolution k A).extMk_surjective α (n + 1) rfl
  obtain ⟨f, rfl⟩ := (hochschildBarResolutionHomEquiv k A M n).surjective φ
  rw [d_comp_hochschildBarResolutionHomEquiv, map_eq_zero_iff _ (AddEquiv.injective _)] at hφ
  exact ⟨⟨f, (mem_hochschildBimoduleCocycles_iff ..).2 hφ⟩, rfl⟩

variable (k A M n) in
/-- **Hochschild cohomology is Ext over the enveloping algebra.** For an algebra `A` that is
projective as a `k`-module and an `A`-bimodule `M`, a `k`-linear isomorphism
`HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)`. It sends the class of a cocycle to the class of the corresponding map
out of the bar resolution: `TauCeti.hochschildBimoduleCohomologyExtEquiv_mk`. -/
noncomputable def hochschildBimoduleCohomologyExtEquiv :
    hochschildBimoduleCohomology k A M n ≃ₗ[k]
      Ext.{w} (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) n :=
  .ofBijective (hochschildBimoduleCohomology.desc n (cocycleExt k A M n)
      fun ψ ↦ (cocycleExt_eq_zero_iff ψ).2) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨ψ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective k A M n x
      rw [hochschildBimoduleCohomology.desc_mk, cocycleExt_eq_zero_iff] at hx
      exact (hochschildBimoduleCohomology.mk_eq_zero_iff ..).2 hx
    · obtain ⟨ψ, rfl⟩ := cocycleExt_surjective α
      exact ⟨_, hochschildBimoduleCohomology.desc_mk ..⟩

/-- The isomorphism `HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)` sends the class of a cocycle `ψ` to the class of
the cocycle `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ⊗ aₙ₊₁ ↦ a₀ ψ(a₁, …, aₙ) aₙ₊₁` of the bar resolution. -/
@[simp]
theorem hochschildBimoduleCohomologyExtEquiv_mk (ψ : hochschildBimoduleCocycles k A M n) :
    hochschildBimoduleCohomologyExtEquiv.{w} k A M n (hochschildBimoduleCohomology.mk k A M n ψ) =
      (hochschildBarResolution k A).extMk (hochschildBarResolutionHomEquiv k A M n ψ) (n + 1) rfl
        (d_comp_hochschildBarResolutionHomEquiv_eq_zero ψ) :=
  hochschildBimoduleCohomology.desc_mk ..

/-- The isomorphism `HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)` is natural in the bimodule `M`. -/
theorem hochschildBimoduleCohomologyExtEquiv_naturality {N : Type u} [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] (g : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (x : hochschildBimoduleCohomology k A M n) :
    hochschildBimoduleCohomologyExtEquiv.{w} k A N n
        (g.hochschildBimoduleCohomologyMap n x) =
      (hochschildBimoduleCohomologyExtEquiv k A M n x).comp (Ext.mk₀ (ModuleCat.ofHom g))
        (add_zero n) := by
  obtain ⟨ψ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective k A M n x
  rw [LinearMap.hochschildBimoduleCohomologyMap_mk, hochschildBimoduleCohomologyExtEquiv_mk,
    hochschildBimoduleCohomologyExtEquiv_mk, ProjectiveResolution.extMk_comp_mk₀]
  congr 1
  exact (hochschildBarResolutionHomEquiv_comp_ofHom g ψ.val).symm

/-- In degree zero, the isomorphism `HH⁰(A, M) ≃ Ext⁰_{Aᵉ}(A, M)` sends the class of a central
element `m` to the class of the bimodule map `a ↦ a m`. -/
theorem hochschildBimoduleCohomologyExtEquiv_zero_mk (ψ : hochschildBimoduleCocycles k A M 0) :
    hochschildBimoduleCohomologyExtEquiv.{w} k A M 0 (hochschildBimoduleCohomology.mk k A M 0 ψ) =
      Ext.mk₀ (ModuleCat.ofHom (hochschildBimoduleCocyclesZeroEquivHom k A M ψ)) := by
  rw [hochschildBimoduleCohomologyExtEquiv_mk,
    ← (hochschildBarResolution k A).extMk_π_f_zero_comp _ 1 rfl]
  congr 1
  refine ModuleCat.hom_ext ((hochschildBarChainsHomEquiv_symm_zero ψ).trans ?_)
  exact LinearMap.ext fun x ↦ congrArg (hochschildBimoduleCocyclesZeroEquivHom k A M ψ)
    (hochschildBarπ_f_zero_hom_apply k A x).symm

end Ext

end TauCeti
