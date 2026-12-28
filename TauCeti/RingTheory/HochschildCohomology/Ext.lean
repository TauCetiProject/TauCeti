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
one, a derivation `D : A → M` goes to the class of `a₀ ⊗ a₁ ⊗ a₂ ↦ a₀ D(a₁) a₂`
(`TauCeti.hochschildBarComplexHomEquiv_ofSubsingleton_apply`).

## Main definitions

* `TauCeti.hochschildBimoduleCohomologyExtEquiv`: the isomorphism `HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)`.

## Main results

* `TauCeti.hochschildBimoduleCohomologyExtEquiv_mk`: its value on the class of a cocycle, through
  the bijection `TauCeti.hochschildBarComplexHomEquiv` between the cochains `Cⁿ(A, M)` and the
  morphisms from the `n`th term of the bar resolution to `M`.
* `TauCeti.hochschildBimoduleCohomologyExtEquiv_naturality`: naturality in the bimodule.
* `TauCeti.hochschildBimoduleCohomologyExtEquiv_zero_mk`: in degree zero it is
  `TauCeti.hochschildBimoduleCocyclesZeroEquivHom`, the bijection between the centre of `M` and the
  bimodule maps `A → M`.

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

section Ext

variable {k A M : Type u} [CommRing k] [Ring A] [Algebra k A] [Module.Projective k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}

omit [Module.Projective k A] in
/-- The morphism `B₀(A) ⟶ M` attached to a central element is the augmentation `B₀(A) ⟶ A`
followed by the map `A → M` attached to this element. -/
private theorem hochschildBarComplexHomEquiv_zero (ψ : hochschildBimoduleCocycles k A M 0) :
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

variable [HasExt.{w} (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))]

variable (k A M n) in
/-- The class in `Extⁿ` of a Hochschild cocycle, through the bar resolution. -/
private noncomputable def cocycleExt : hochschildBimoduleCocycles k A M n →ₗ[k]
    Ext.{w} (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) n where
  toFun ψ := (hochschildBarResolution k A).extMk (hochschildBarComplexHomEquiv k A M n ψ)
    (n + 1) rfl (d_comp_hochschildBarComplexHomEquiv_eq_zero ψ)
  map_add' ψ φ := by
    rw [ProjectiveResolution.add_extMk]
    simp only [Submodule.coe_add, map_add]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ProjectiveResolution.smul_extMk]
    simp only [Submodule.coe_smul, LinearEquiv.map_smul]

private theorem cocycleExt_eq_zero_iff (ψ : hochschildBimoduleCocycles k A M n) :
    cocycleExt.{w} k A M n ψ = 0 ↔ ψ.val ∈ hochschildBimoduleCoboundaries k A M n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot]
    exact ((hochschildBarResolution k A).extMk_eq_zero_iff_eq_zero _ 1 rfl
      (d_comp_hochschildBarComplexHomEquiv_eq_zero ψ)).trans
      (LinearEquiv.map_eq_zero_iff (hochschildBarComplexHomEquiv k A M 0))
  | succ n =>
    rw [mem_hochschildBimoduleCoboundaries_succ_iff]
    refine ((hochschildBarResolution k A).extMk_eq_zero_iff _ (n + 2) rfl
      (d_comp_hochschildBarComplexHomEquiv_eq_zero ψ) n rfl).trans ?_
    refine (hochschildBarComplexHomEquiv k A M n).surjective.exists.trans
      (exists_congr fun f ↦ ?_)
    dsimp only [hochschildBarResolution_complex]
    rw [d_comp_hochschildBarComplexHomEquiv, EmbeddingLike.apply_eq_iff_eq]

private theorem cocycleExt_surjective : Function.Surjective (cocycleExt.{w} k A M n) := by
  intro α
  obtain ⟨φ, hφ, rfl⟩ := (hochschildBarResolution k A).extMk_surjective α (n + 1) rfl
  obtain ⟨f, rfl⟩ := (hochschildBarComplexHomEquiv k A M n).surjective φ
  dsimp only [hochschildBarResolution_complex] at hφ
  rw [d_comp_hochschildBarComplexHomEquiv, LinearEquiv.map_eq_zero_iff] at hφ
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
      (hochschildBarResolution k A).extMk (hochschildBarComplexHomEquiv k A M n ψ) (n + 1) rfl
        (d_comp_hochschildBarComplexHomEquiv_eq_zero ψ) :=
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
  exact (hochschildBarComplexHomEquiv_comp_ofHom g ψ.val).symm

/-- In degree zero, the isomorphism `HH⁰(A, M) ≃ Ext⁰_{Aᵉ}(A, M)` sends the class of a central
element `m` to the class of the bimodule map `a ↦ a m`. -/
theorem hochschildBimoduleCohomologyExtEquiv_zero_mk (ψ : hochschildBimoduleCocycles k A M 0) :
    hochschildBimoduleCohomologyExtEquiv.{w} k A M 0 (hochschildBimoduleCohomology.mk k A M 0 ψ) =
      Ext.mk₀ (ModuleCat.ofHom (hochschildBimoduleCocyclesZeroEquivHom k A M ψ)) := by
  rw [hochschildBimoduleCohomologyExtEquiv_mk,
    ← (hochschildBarResolution k A).extMk_π_f_zero_comp _ 1 rfl
      (by rw [← Category.assoc, ProjectiveResolution.complex_d_comp_π_f_zero, Limits.zero_comp])]
  congr 1
  exact hochschildBarComplexHomEquiv_zero ψ

end Ext

end TauCeti
