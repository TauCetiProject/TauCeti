/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Base change of a tensor product, and injectivity of base-change maps

If `f : M →ₗ[R] N` and `g : M' →ₗ[R] N'` exhibit the `S`-modules `N` and `N'` as base changes of
`M` and `M'` along `R → S`, then `m ⊗ m' ↦ f m ⊗ g m'` exhibits `N ⊗[S] N'` as the base change of
`M ⊗[R] M'`. On the concrete models this is Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`,
`S ⊗[R] (M ⊗[R] M') ≃ (S ⊗[R] M) ⊗[S] (S ⊗[R] M')`; the statement here is its form for the
abstract `IsBaseChange` interface, alongside Mathlib's `IsBaseChange.prodMap` for products.
Mathlib's `isBaseChange_tensorProduct_map` is the analogous statement when only one factor is
base changed and the tensor product stays over the base ring.

If `f : M →ₗ[R] N` exhibits `N` as the base change of `M` along `R → S`, then the `S`-linear map
`S ⊗[R] M →ₗ[S] N` it induces, Mathlib's `LinearMap.liftBaseChange`, is bijective: it is the
equivalence `IsBaseChange.equiv`. Conversely, this bijectivity characterizes base changes. A
linear map between two base changes of `M` that is compatible with the base-change maps is
bijective.
The original map `f` is also injective whenever the scalar-unit map `m ↦ 1 ⊗ m` is injective.

Base change of linear maps is compatible with the induced maps `S ⊗[R] M →ₗ[S] N`: a commutative
square of `R`-linear maps gives a commutative square of the induced `S`-linear maps. The map
induced on a finite product is injective as soon as each factor induces an injective map.

For any localization, extension also preserves injectivity of a linear map into a module over
the localized semiring, without requiring its image to span the target.

The image of a base change map spans its target over the extended scalars, and for an
`R'`-algebra `A` the tensors `a ⊗ f m` generate `A ⊗[R'] M'` additively.

Cancellation across a tensor pushout is natural in the module. The intermediate-base
linear comparison composes two such cancellations and transports the tensor scalar action.

## Main results

* `Module.Basis.isBaseChange_of_map_basis`: a map carrying a basis to a basis over extended
  scalars is a base-change map.
* `Module.Basis.isPushout_of_algebraMap_eq`: compatible bases identify an algebra as the scalar
  extension of an under-semiring model.
* `IsBaseChange.tensorProduct`: a tensor product of base changes is a base change of the tensor
  product.
* `IsBaseChange.liftBaseChange_bijective`, `IsBaseChange.liftBaseChange_injective`: the map
  `S ⊗[R] M →ₗ[S] N` induced by a base change is bijective, in particular injective.
* `IsBaseChange.iff_liftBaseChange_bijective`: conversely, bijectivity of the induced map
  characterizes base changes.
* `IsBaseChange.bijective_of_comp_eq`: a linear map between two base changes of the same module
  that is compatible with the base-change maps is bijective.
* `IsBaseChange.injective_of_tensorProduct_mk_injective`: a base-change map is injective when
  the scalar-unit map `M → S ⊗[R] M` is injective.
* `IsBaseChange.of_surjective_algebraMap`: along a surjective `algebraMap R S`, every bijective
  `R`-linear map to an `S`-module is a base-change map.
* `LinearMap.liftBaseChange_comp_baseChange`: naturality of the induced map `S ⊗[R] M → N`.
* `LinearMap.liftBaseChange_pi_injective`: injectivity of the induced map on finite products.
* `LinearMap.liftBaseChange_injective`: extension to a localization preserves injectivity of a
  map into a module over the localized semiring, without a full-span hypothesis.
* `IsBaseChange.span_range_eq_top`: the image of a base change map spans its target over `R'`.
* `IsBaseChange.span_image_eq_map_baseChange`: the span of the image of a submodule under a base
  change map is its extension of scalars.
* `IsBaseChange.cancelBaseChange`: for a base change `f : M → M'` along `R → R'` and an
  `R'`-algebra `A`, the isomorphism `A ⊗[R'] M' ≃ A ⊗[R] M` sending `a ⊗ f m` to `a ⊗ m`.
* `IsBaseChange.cancelBaseChange_trans_cancelBaseChange`: cancelling two successive base changes
  is cancelling the composite base change.
* `IsBaseChange.tensorProduct_induction`: induction on `A ⊗[R'] M'` over the tensors `a ⊗ f m`.
* `IsBaseChange.restrictScalars_cancelBaseChange`: for a ring `A`, `cancelBaseChange` is Mathlib's
  `R'`-linear `IsBaseChange.tensorEquiv`.
* `IsBaseChange.liftₛₗ`, `IsBaseChange.liftₛₗ_apply`, `IsBaseChange.eq_liftₛₗ_iff`: extending a
  `γ`-semilinear map along a base change `IsBaseChange R' h` to a `γ'`-semilinear map characterized
  by its values on the image of `h`.
* `Algebra.TensorProduct.smul_eq_zero_imp_of_baseChange`: containment of scalar kernels
  transports along the intermediate-base comparison.
* `Subalgebra.ker_algebraMap_comap_tensor_subalgebra`: a description of the scalar kernel
  by contraction from a tensor product restricts to an intermediate subalgebra.
-/

public section

open scoped TensorProduct

/-- A linear map carrying a basis to a basis over the extended scalars is a base-change map. -/
theorem Module.Basis.isBaseChange_of_map_basis
    {A S M N ι : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [Module S N]
    [IsScalarTower A S N] (c : Basis ι A M) (b : Basis ι S N) (f : M →ₗ[A] N)
    (h : ∀ i, f (c i) = b i) : IsBaseChange S f := by
  have he : (Finsupp.linearCombination A b).comp c.repr.toLinearMap = f := by
    apply c.ext
    intro i
    simp [h]
  have hbase := (IsBaseChange.of_basis A b).comp_equiv c.repr (Finsupp.linearCombination A b)
  rwa [he] at hbase

/-- Compatible bases identify an algebra as the scalar extension of an under-semiring model. -/
theorem Module.Basis.isPushout_of_algebraMap_eq
    {A S C B ι : Type*} [CommSemiring A] [CommSemiring S] [CommSemiring C]
    [CommSemiring B] [Algebra A S] [Algebra A C] [Algebra S B] [Algebra C B]
    [Algebra A B] [IsScalarTower A S B] [IsScalarTower A C B]
    (c : Basis ι A C) (b : Basis ι S B)
    (h : ∀ i, algebraMap C B (c i) = b i) : Algebra.IsPushout A S C B :=
  ⟨c.isBaseChange_of_map_basis b (IsScalarTower.toAlgHom A C B).toLinearMap h⟩

variable {R S M M' N N' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

/-- **Base change commutes with tensor products.** If `f` and `g` exhibit `N` and `N'` as base
changes of `M` and `M'` along `R → S`, then `m ⊗ m' ↦ f m ⊗ g m'` exhibits `N ⊗[S] N'` as the
base change of `M ⊗[R] M'`. -/
theorem IsBaseChange.tensorProduct {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    (hf : IsBaseChange S f) (hg : IsBaseChange S g) :
    IsBaseChange S (TensorProduct.mapOfCompatibleSMul S R R N N' ∘ₗ TensorProduct.map f g) := by
  refine IsBaseChange.of_equiv
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S M M').trans
      (TensorProduct.congr hf.equiv hg.equiv)) fun x ↦ ?_
  induction x with
  | tmul m m' => simp [IsBaseChange.equiv_tmul]
  | add x y hx hy => simp_all [TensorProduct.tmul_add]

/-- If `f` exhibits `N` as the base change of `M` along `R → S`, then the induced `S`-linear map
`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is bijective, since it is the equivalence `hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_bijective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Bijective (f.liftBaseChange S) := by
  have : f.liftBaseChange S = hf.equiv.toLinearMap := by
    ext
    simp [IsBaseChange.equiv_tmul]
  rw [this]
  exact hf.equiv.bijective

/-- A linear map `f` exhibits `N` as the base change of `M` along `R → S` exactly when the induced
`S`-linear map `f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is bijective. -/
theorem IsBaseChange.iff_liftBaseChange_bijective {f : M →ₗ[R] N} :
    IsBaseChange S f ↔ Function.Bijective (f.liftBaseChange S) :=
  ⟨IsBaseChange.liftBaseChange_bijective, fun h ↦
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) fun x ↦ by simp⟩

/-- **Comparison of two base changes.** If `f : M →ₗ[R] N` and `g : M →ₗ[R] N'` both exhibit
base changes of `M` along `R → S`, then every `S`-linear map `φ : N →ₗ[S] N'` with `φ ∘ f = g` is
bijective: it is the composite `hg.equiv ∘ hf.equiv.symm` of the two base-change equivalences. -/
theorem IsBaseChange.bijective_of_comp_eq {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {g : M →ₗ[R] N'} (hg : IsBaseChange S g) (φ : N →ₗ[S] N') (h : ∀ m, φ (f m) = g m) :
    Function.Bijective φ := by
  have : φ = hg.equiv.toLinearMap ∘ₗ hf.equiv.symm.toLinearMap :=
    hf.algHom_ext _ _ fun m ↦ by simp [IsBaseChange.equiv_symm_apply, IsBaseChange.equiv_tmul, h]
  rw [this]
  exact hg.equiv.bijective.comp hf.equiv.symm.bijective

/-- If `f` exhibits `N` as the base change of `M` along `R → S`, then the induced `S`-linear map
`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is injective, since it is the equivalence `hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_injective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Injective (f.liftBaseChange S) :=
  hf.liftBaseChange_bijective.1

/-- A base-change map is injective whenever the scalar-unit map `m ↦ 1 ⊗ m` is injective,
since the original map factors through this map and the base-change equivalence. -/
theorem IsBaseChange.injective_of_tensorProduct_mk_injective {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) (hinj : Function.Injective (TensorProduct.mk R S M 1)) :
    Function.Injective f := by
  intro x y hxy
  apply hinj
  apply hf.equiv.injective
  simpa only [TensorProduct.mk_apply, hf.equiv_tmul, one_smul] using hxy

/-- **Base change along a surjection.** If `algebraMap R S` is surjective, every bijective
`R`-linear map `f : M → N` to an `S`-module exhibits `N` as the base change of `M` to `S`. -/
theorem IsBaseChange.of_surjective_algebraMap (hS : Function.Surjective (algebraMap R S))
    {f : M →ₗ[R] N} (hf : Function.Bijective f) : IsBaseChange S f := by
  let e := LinearEquiv.ofBijective f hf
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ⟨?_, ?_, ?_⟩
  · -- `g ∘ f⁻¹` is `S`-linear: every scalar of `S` comes from `R`.
    refine
      { toFun := g ∘ e.symm
        map_add' := fun x y ↦ by simp only [Function.comp_apply, map_add]
        map_smul' := fun s x ↦ ?_ }
    obtain ⟨r, rfl⟩ := hS s
    simp only [Function.comp_apply, RingHom.id_apply, algebraMap_smul, map_smul]
  · ext m
    exact congrArg g (e.symm_apply_apply m)
  · intro g' hg'
    ext n
    obtain ⟨m, rfl⟩ := hf.surjective n
    simpa [e] using LinearMap.congr_fun hg' m

section

variable (S) {M₁ M₂ N₁ N₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁]
  [AddCommMonoid N₂] [Module R M₁] [Module R M₂] [Module R N₁] [Module R N₂] [Module S N₁]
  [Module S N₂] [IsScalarTower R S N₁] [IsScalarTower R S N₂]

/-- The base change of `f` followed by the map induced by `h₂` is the map induced by `h₁` followed
by `f'`, whenever `h₂ ∘ f = f' ∘ h₁`. -/
theorem LinearMap.liftBaseChange_comp_baseChange {h₁ : M₁ →ₗ[R] N₁} {h₂ : M₂ →ₗ[R] N₂}
    {f : M₁ →ₗ[R] M₂} {f' : N₁ →ₗ[S] N₂}
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) :
    (h₂.liftBaseChange S).comp (f.baseChange S) = f'.comp (h₁.liftBaseChange S) := by
  ext m
  simpa using congr($comm m)

/-- The map `S ⊗[R] (∀ i, M i) → ∀ i, N i` induced by a finite product of maps `f i : M i → N i` is
injective if each `S ⊗[R] M i → N i` is. -/
theorem LinearMap.liftBaseChange_pi_injective {ι : Type*} [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (M i)]
    [∀ i, Module R (N i)] [∀ i, Module S (N i)] [∀ i, IsScalarTower R S (N i)]
    (f : ∀ i, M i →ₗ[R] N i) (hf : ∀ i, Function.Injective ((f i).liftBaseChange S)) :
    Function.Injective ((LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S) := by
  classical
  cases nonempty_fintype ι
  have h : (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S =
      (LinearMap.pi fun i ↦ (f i).liftBaseChange S ∘ₗ LinearMap.proj i) ∘ₗ
        (TensorProduct.piRight R S S M).toLinearMap := by
    ext x i
    simp
  rw [h, LinearMap.coe_comp]
  exact Function.Injective.comp (fun _ _ hxy ↦ funext fun i ↦ hf i (congrFun hxy i))
    (TensorProduct.piRight R S S M).injective

end

section

variable {R K M V : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a localization `K = S⁻¹R`, extension of an injective `R`-linear map into a `K`-module
remains injective. Neither freeness, finite generation nor a full-span hypothesis is needed. -/
theorem LinearMap.liftBaseChange_injective (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] (hf : Function.Injective f) : Function.Injective (f.liftBaseChange K) := by
  refine IsLocalizedModule.injective_of_map_eq S (TensorProduct.mk R K M 1)
    (g := (f.liftBaseChange K).restrictScalars R) ?_
  intro x y h
  exact congrArg (fun m ↦ 1 ⊗ₜ[R] m) (hf (by simpa using h))

end

namespace IsBaseChange

/-- The image of a base change map `f : M →ₗ[R] M'` spans `M'` over the extended scalars `R'`. -/
theorem span_range_eq_top {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
    [IsScalarTower R R' M'] {f : M →ₗ[R] M'} (hf : IsBaseChange R' f) :
    Submodule.span R' (Set.range f) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun n ↦ ?_
  induction n using hf.inductionOn with
  | tmul a => exact Submodule.subset_span ⟨a, rfl⟩
  | smul r n hn => exact Submodule.smul_mem _ r hn
  | add n₁ n₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

/-- For a base change `ρ : M → N` along `R → S`, the `S`-span of the image of an `R`-submodule `P`
of `M` is the image of its extension of scalars `S ⊗ P` under the identification
`S ⊗[R] M ≃ N`. -/
theorem span_image_eq_map_baseChange {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {ρ : M →ₗ[R] N} (hρ : IsBaseChange S ρ) (P : Submodule R M) :
    Submodule.span S (ρ '' P) = (P.baseChange S).map hρ.equiv.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  exact Set.image_congr fun m _ ↦ by simp [hρ.equiv_tmul]

section CancelBaseChange

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommSemiring A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

/-- For a base change `f : M → M'` along `R → R'` and an `R'`-algebra `A`, the `A`-linear
isomorphism `A ⊗[R'] M' ≃ A ⊗[R] M` sending `a ⊗ f m` to `a ⊗ m`
(`IsBaseChange.cancelBaseChange_tmul`). For `M' = R' ⊗[R] M` with the canonical base change map
`f m = 1 ⊗ₜ m` it is Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`. For a
ring `A` it is Mathlib's `R'`-linear `IsBaseChange.tensorEquiv`, made `A`-linear
(`IsBaseChange.restrictScalars_cancelBaseChange`). -/
noncomputable def cancelBaseChange : A ⊗[R'] M' ≃ₗ[A] A ⊗[R] M :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) hf.equiv.symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' A A M)

@[simp]
theorem cancelBaseChange_tmul (a : A) (m : M) : hf.cancelBaseChange A (a ⊗ₜ f m) = a ⊗ₜ m := by
  simp [cancelBaseChange]

@[simp]
theorem cancelBaseChange_symm_tmul (a : A) (m : M) :
    (hf.cancelBaseChange A).symm (a ⊗ₜ m) = a ⊗ₜ f m :=
  (LinearEquiv.symm_apply_eq _).2 (hf.cancelBaseChange_tmul A a m).symm

end CancelBaseChange

section CancelBaseChangeTrans

variable {R R' R'' M M' M'' : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring R'']
  [Algebra R R'] [Algebra R' R''] [Algebra R R''] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  [AddCommMonoid M''] [Module R'' M''] [Module R' M''] [Module R M''] [IsScalarTower R' R'' M'']
  [IsScalarTower R R'' M''] [IsScalarTower R R' M''] {f : M →ₗ[R] M'} {g : M' →ₗ[R'] M''}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R'' g)
  (hgf : IsBaseChange R'' (g.restrictScalars R ∘ₗ f))
  (A : Type*) [CommSemiring A] [Algebra R A] [Algebra R' A] [Algebra R'' A]
  [IsScalarTower R R' A] [IsScalarTower R' R'' A] [IsScalarTower R R'' A]

/-- **`cancelBaseChange` is transitive.** For base changes `f : M → M'` along `R → R'` and
`g : M' → M''` along `R' → R''`, cancelling `g` and then `f` is cancelling `g ∘ f`: both send
`a ⊗ g (f m)` to `a ⊗ m`. -/
theorem cancelBaseChange_trans_cancelBaseChange :
    (hg.cancelBaseChange A).trans (hf.cancelBaseChange A) = hgf.cancelBaseChange A := by
  refine LinearEquiv.symm_bijective.injective (LinearEquiv.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [LinearEquiv.trans_symm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CancelBaseChangeTrans

section Induction

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommSemiring A] [Algebra R' A]

include hf in
/-- **Induction on `A ⊗[R'] M'` for a base change `M'` of `M`.** A property of the elements of
`A ⊗[R'] M'` which is closed under addition holds as soon as it holds on the tensors `a ⊗ f m`,
since `M'` is generated over `R'` by the image of `f`. -/
@[elab_as_elim]
theorem tensorProduct_induction {motive : A ⊗[R'] M' → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ (a : A) (m : M), motive (a ⊗ₜ f m)) (x : A ⊗[R'] M') : motive x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul a m' =>
    induction m' using hf.inductionOn generalizing a with
    | tmul m => exact tmul a m
    | smul s n h => rw [← TensorProduct.smul_tmul]; exact h _
    | add n₁ n₂ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add _ _ (h₁ a) (h₂ a)

end Induction

section TensorEquiv

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

/-- For a ring `A`, `IsBaseChange.cancelBaseChange` restricted to `R'`-linearity is Mathlib's
`IsBaseChange.tensorEquiv`. -/
theorem restrictScalars_cancelBaseChange :
    (hf.cancelBaseChange A).restrictScalars R' = hf.tensorEquiv A := by
  refine LinearEquiv.ext fun x ↦ ?_
  induction x using hf.tensorProduct_induction A with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a m => simp [tensorEquiv, hf.equiv_symm_apply]

end TensorEquiv

section LiftSemilinear

variable {R R' S M M' N : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] [AddCommMonoid N] [Module S N]
  {h : M →ₗ[R] M'} (hbc : IsBaseChange R' h) {γ : R →+* S} (γ' : R' →+* S)
  [RingHomCompTriple (algebraMap R R') γ' γ]

/-- Extending a `γ`-semilinear map `f : M →ₛₗ[γ] N` along a base change `hbc : IsBaseChange R' h`
to a `γ'`-semilinear map `M' →ₛₗ[γ'] N`, where `γ = γ'.comp (algebraMap R R')`. -/
noncomputable def liftₛₗ (f : M →ₛₗ[γ] N) : M' →ₛₗ[γ'] N :=
  letI : Module R' N := Module.compHom N γ'
  letI : Module R N := Module.compHom N (algebraMap R R')
  haveI : IsScalarTower R R' N := IsScalarTower.of_compHom R R' N
  have hcompat : ∀ (r : R) (n : N), r • n = γ r • n := fun r n ↦ by
    rw [MulAction.compHom_smul_def (algebraMap R R').toMonoidHom,
      MulAction.compHom_smul_def γ'.toMonoidHom]
    exact congrArg (· • n)
      (RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R R') (σ₂₃ := γ') (σ₁₃ := γ))
  (hbc.lift (f.toLinearMapOfCompHom hcompat)).toSemilinearMapOfCompHom fun r n ↦
    MulAction.compHom_smul_def γ'.toMonoidHom r n

/-- The semilinear base-change lift `hbc.liftₛₗ γ' f` agrees with `f` on the image of `h`. -/
@[simp]
theorem liftₛₗ_apply (f : M →ₛₗ[γ] N) (x : M) : hbc.liftₛₗ γ' f (h x) = f x := by
  simp only [liftₛₗ, LinearMap.coe_toSemilinearMapOfCompHom, hbc.lift_eq,
    LinearMap.coe_toLinearMapOfCompHom]

/-- A `γ'`-semilinear map `g : M' →ₛₗ[γ'] N` equals `hbc.liftₛₗ γ' f` if and only if it agrees
with `f` on the image of `h`. -/
theorem eq_liftₛₗ_iff (f : M →ₛₗ[γ] N) (g : M' →ₛₗ[γ'] N) :
    g = hbc.liftₛₗ γ' f ↔ ∀ x : M, g (h x) = f x :=
  ⟨fun hg x ↦ by simp [hg], fun hg ↦
    LinearMap.ext_on_range hbc.span_range_eq_top fun x ↦ by simp [hg]⟩

end LiftSemilinear

end IsBaseChange

open TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

/-- Tensoring an algebra equivalence with the identity transports the left scalar action. -/
theorem congr_refl_smul {R B C K : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing K] [Algebra R B] [Algebra R C] [Algebra R K]
    (e : B ≃ₐ[R] C) (b : B) (x : B ⊗[R] K) :
    congr e (AlgEquiv.refl : K ≃ₐ[R] K) (b • x) =
      e b • congr e (AlgEquiv.refl : K ≃ₐ[R] K) x := by
  induction x with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul y z => simp [congr_apply, smul_tmul', smul_eq_mul]

variable {R₀ R₁ S₀ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁]
  [Algebra R₀ S₀]

variable (M : Type*) [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [IsScalarTower R₀ R₁ M]

/-- Cancellation across a pushout sends a pure tensor to scalar multiplication. -/
@[simp]
lemma _root_.Algebra.IsPushout.cancelBaseChange_tmul_tmul (r : R₁) (s : S₀)
    (x : M) :
    Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) M
      ((r ⊗ₜ[R₀] s) ⊗ₜ[R₁] x) = s ⊗ₜ (r • x) := by
  apply (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁
    (R₁ ⊗[R₀] S₀) M).symm.injective
  simp only [LinearEquiv.symm_apply_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
    right_algebraMap_apply, ← smul_tmul, smul_tmul', smul_eq_mul, mul_one]

/-- Cancellation across a pushout is natural in the module. -/
lemma _root_.Algebra.IsPushout.cancelBaseChange_lTensor {N' : Type*}
    [AddCommGroup N'] [Module R₀ N'] [Module R₁ N']
    [IsScalarTower R₀ R₁ N'] (f : N' →ₗ[R₁] M)
    (y : (R₁ ⊗[R₀] S₀) ⊗[R₁] N') :
    Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) M
      (f.lTensor _ y) =
      (f.restrictScalars R₀).lTensor S₀
        (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) N' y) := by
  induction y with
  | add z y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    induction z with
    | add z y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul r s => simp [Algebra.IsPushout.cancelBaseChange_tmul_tmul]

end Algebra.TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

variable {R₀ R₁ S₀ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁]
  [Algebra R₀ S₀]
variable (M : Type*) [AddCommGroup M] [Module R₀ M]
  [Module R₁ M] [IsScalarTower R₀ R₁ M]

/-- Cancellation intertwines the tensor-product scalar action. -/
@[simp]
lemma _root_.Algebra.IsPushout.cancelBaseChange_tmul_smul (r : R₁) (s : S₀)
    (y : (R₁ ⊗[R₀] S₀) ⊗[R₁] M) :
    Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) M
      ((r ⊗ₜ[R₀] s : R₁ ⊗[R₀] S₀) • y) =
      s • (DistribSMul.toLinearMap R₀ M r).lTensor S₀
        (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) M y) := by
  induction y with
  | add z y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul z x =>
    induction z with
    | add z y hx hy => simp only [add_tmul, smul_add, map_add, hx, hy]
    | tmul r' s' =>
      simp [smul_tmul', smul_eq_mul, mul_smul]

variable {A : Type*} [CommRing A] [Algebra R₀ A]

/-- The `S₀`-linear comparison of `(R₁ ⊗[R₀] S₀) ⊗[R₁] M` and
`(A ⊗[R₀] S₀) ⊗[A] M` through `S₀ ⊗[R₀] M`. The comparison uses only the two
algebra structures over `R₀` and the corresponding module structures on `M`. -/
noncomputable def baseChangeTensorEquiv (M : Type*)
    [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁
      M] [IsScalarTower R₀ A M] :
    (R₁ ⊗[R₀] S₀) ⊗[R₁] M ≃ₗ[S₀] (A ⊗[R₀] S₀) ⊗[A]
      M :=
  (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁
    (R₁ ⊗[R₀] S₀) M).trans
      (Algebra.IsPushout.cancelBaseChange R₀ S₀ A
        (A ⊗[R₀] S₀) M).symm

/-- The intermediate-base comparison on a pure tensor. -/
@[simp]
lemma baseChangeTensorEquiv_tmul_tmul (M : Type*) [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M]
    (r : R₁) (s : S₀) (x : M) :
    baseChangeTensorEquiv (A := A) M ((r ⊗ₜ[R₀] s) ⊗ₜ[R₁] x) =
      ((1 : A) ⊗ₜ[R₀] s) ⊗ₜ[A] (r • x) := by
  simp only [baseChangeTensorEquiv, LinearEquiv.trans_apply,
    Algebra.IsPushout.cancelBaseChange_tmul_tmul, Algebra.IsPushout.cancelBaseChange_symm_tmul,
    right_algebraMap_apply]

/-- The inverse intermediate-base comparison on a pure tensor. -/
@[simp]
lemma baseChangeTensorEquiv_symm_tmul_tmul (M : Type*) [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M]
    (a : A) (s : S₀) (x : M) :
    (baseChangeTensorEquiv (A := A) M).symm ((a ⊗ₜ[R₀] s) ⊗ₜ[A] x) =
      ((1 : R₁) ⊗ₜ[R₀] s) ⊗ₜ[R₁] (a • x) := by
  apply (baseChangeTensorEquiv (A := A) M).symm_apply_eq.mpr
  rw [baseChangeTensorEquiv_tmul_tmul, one_smul]
  apply (Algebra.IsPushout.cancelBaseChange R₀ S₀ A (A ⊗[R₀] S₀) M).injective
  simp only [Algebra.IsPushout.cancelBaseChange_tmul_tmul, one_smul]

variable [Algebra R₁ A] [IsScalarTower R₀ R₁ A]

/-- Changing the intermediate base intertwines the two tensor-product scalar actions. -/
@[simp]
lemma baseChangeTensorEquiv_smul (M : Type*) [AddCommGroup M]
    [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁
      M] [IsScalarTower R₀ A M]
    [IsScalarTower R₁ A M] (s : R₁ ⊗[R₀] S₀) (y : (R₁ ⊗[R₀]
      S₀) ⊗[R₁] M) :
    baseChangeTensorEquiv M (s • y) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) s
        •
        baseChangeTensorEquiv (A := A) M y := by
  apply (Algebra.IsPushout.cancelBaseChange R₀ S₀ A
    (A ⊗[R₀] S₀) M).injective
  simp only [baseChangeTensorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  induction s with
  | add z y hx hy => simp only [add_smul, map_add, hx, hy]
  | tmul r s =>
    rw [Algebra.IsPushout.cancelBaseChange_tmul_smul, Algebra.TensorProduct.map_tmul,
      Algebra.IsPushout.cancelBaseChange_tmul_smul,
      LinearEquiv.apply_symm_apply]
    congr 2
    ext x
    simp [IsScalarTower.toAlgHom_apply]

/-- A containment of scalar kernels is preserved when changing the intermediate base ring. -/
lemma smul_eq_zero_imp_of_baseChange {R₀ R₁ A S₀ : Type*}
    [CommRing R₀] [CommRing R₁] [CommRing A] [CommRing S₀]
    [Algebra R₀ R₁] [Algebra R₀ A] [Algebra R₁ A] [Algebra R₀ S₀] [IsScalarTower R₀ R₁ A]
    (M : Type*) [AddCommGroup M] [Module R₀ M] [Module R₁ M] [Module A M]
    [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M] [IsScalarTower R₁ A M]
    (f t : R₁ ⊗[R₀] S₀)
    (h : ∀ x : (A ⊗[R₀] S₀) ⊗[A] M,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A)
        (AlgHom.id R₀ S₀) f • x = 0 →
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A)
        (AlgHom.id R₀ S₀) t • x = 0) :
    ∀ x : (R₁ ⊗[R₀] S₀) ⊗[R₁] M,
      f • x = 0 → t • x = 0 := by
  intro x hv
  apply (Algebra.TensorProduct.baseChangeTensorEquiv (A := A) M).injective
  rw [Algebra.TensorProduct.baseChangeTensorEquiv_smul, LinearEquiv.map_zero]
  apply h
  rw [← Algebra.TensorProduct.baseChangeTensorEquiv_smul, hv, LinearEquiv.map_zero]

end Algebra.TensorProduct

/-- A scalar-kernel description over an algebra restricts to each intermediate subalgebra
through the corresponding map of tensor products. -/
lemma Subalgebra.ker_algebraMap_comap_tensor_subalgebra
    {R₀ A S₀ K : Type*} [CommRing R₀] [CommRing A]
    [CommRing S₀] [CommRing K] [Algebra R₀ A] [Algebra R₀ S₀]
    [Algebra A K] (R₁ : Subalgebra R₀ A)
    (prime : Ideal (A ⊗[R₀] S₀))
    (hK : RingHom.ker (algebraMap A K) =
      prime.comap (algebraMap A (A ⊗[R₀] S₀))) :
    RingHom.ker (algebraMap R₁ K) =
      (prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom).comap
        (algebraMap R₁ (R₁ ⊗[R₀] S₀)) := by
  ext r
  have h1 : Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)
      (algebraMap R₁ (R₁ ⊗[R₀] S₀) r) =
        algebraMap A (A ⊗[R₀] S₀) r := by
    -- Each left algebra map sends a scalar to its tensor with the unit.
    change Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀) (r ⊗ₜ[R₀] 1) = _
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.algebraMap_apply]
    simp
  -- Restriction through the subalgebra gives the same scalar in the residue algebra.
  change algebraMap A K r = 0 ↔ _
  rw [← RingHom.mem_ker, hK, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
  exact iff_of_eq (congrArg (· ∈ prime) h1.symm)
