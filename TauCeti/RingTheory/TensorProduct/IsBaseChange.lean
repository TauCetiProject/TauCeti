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
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Projective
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
equivalence `IsBaseChange.equiv` (`IsBaseChange.equiv_toLinearMap`). Conversely, this bijectivity
characterizes base changes. Given one base change `f : M →ₗ[R] N` of `M`, an `S`-linear map
`φ : N →ₗ[S] N'` compatible with `g : M →ₗ[R] N'` is bijective if and only if `g` is also a base
change of `M`.
Whenever `f.liftBaseChange S` is injective, `f` itself is injective if and only if the scalar-unit
map `m ↦ 1 ⊗ m` is injective.
For a bijective `R`-linear map `f : M →ₗ[R] N` into an `S`-module, `f` is a base-change map if and
only if the `R`- and `S`-actions satisfy `TensorProduct.CompatibleSMul R S S N`, which holds in
particular whenever `algebraMap R S` is surjective.

Base change of linear maps is compatible with the induced maps `S ⊗[R] M →ₗ[S] N`: a commutative
square of `R`-linear maps gives a commutative square of the induced `S`-linear maps. The map
induced on a finite product is injective if and only if each factor induces an injective map.

For any localization `K = S⁻¹R`, the map `K ⊗[R] M →ₗ[K] V` induced by `f : M →ₗ[R] V` is
injective if and only if elements with the same image under `f` are identified by some `s ∈ S`;
in particular, extension preserves injectivity of `f` without requiring its image to span `V`.

The image of a base change map spans its target over the extended scalars, and for any `R'`-module
`P` the tensors `p ⊗ f m` generate `P ⊗[R'] M'` additively.
For any linear map `f`, a restriction `P → Q` of `f` to submodules is a base change exactly when
`R' ⊗[R] P → R' ⊗[R] M` is injective, the comparison `R' ⊗[R] M → M'` is injective on the
extension of `P` and `f(P)` spans `Q`.

Over a base-changed algebra: if `φ : A → B` exhibits `B` as `S ⊗[R] A` and the `B`-module `N`
is `S ⊗[R] M` compatibly with `φ`, every `A`-linear map `f : Aᵏ → M` has a `B`-linear base change
`f' : Bᵏ → N`, and a finitely generated projective `M` has a finitely generated projective `N`.

Power annihilation of a universal multiplication kernel descends to membership in extended
ideals after changing the intermediate base, using `Algebra.TensorProduct.baseChangeTensorEquiv`
from `TauCeti.LinearAlgebra.TensorProduct.ScalarExtension`.

## Main results

* `Module.Basis.isBaseChange_of_map_basis`: a map carrying a basis to a basis over extended
  scalars is a base-change map.
* `Module.Basis.isPushout_of_algebraMap_eq`: compatible bases identify an algebra as the scalar
  extension of an under-semiring model.
* `Module.Basis.isLocalizedModule_of_map_basis`,
  `Module.Basis.isLocalizedModule_of_map_basis_of_smul_eq`: a linear map sending a basis to a basis
  over a localization at the image of a submonoid `T` is a localization at `T`.
* `IsBaseChange.tensorProduct`: a tensor product of base changes is a base change of the tensor
  product.
* `IsBaseChange.equiv_toLinearMap`: the underlying `S`-linear map of `hf.equiv` is
  `f.liftBaseChange S`.
* `IsBaseChange.liftBaseChange_bijective`, `IsBaseChange.liftBaseChange_injective`: the map
  `S ⊗[R] M →ₗ[S] N` induced by a base change is bijective, in particular injective.
* `IsBaseChange.iff_liftBaseChange_bijective`: conversely, bijectivity of the induced map
  characterizes base changes.
* `IsBaseChange.bijective_iff_of_comp_eq`: a compatible `S`-linear map out of a base change is
  bijective if and only if its composite with the base-change map is also a base change.
* `IsBaseChange.apply_equiv_eq_liftBaseChange_smul`: an `S`-linear map on a base change given by
  `f m ↦ c m • t` is `x ↦ c.liftBaseChange S x • t` under `hf.equiv`.
* `LinearMap.injective_iff_tensorProduct_mk_injective`: when `f.liftBaseChange S` is injective,
  `f` is injective if and only if the scalar-unit map `M → S ⊗[R] M` is injective.
* `IsBaseChange.iff_compatibleSMul_of_bijective`: a bijective `R`-linear map to an `S`-module is a
  base-change map if and only if `TensorProduct.CompatibleSMul R S S N` holds.
* `IsBaseChange.of_surjective_algebraMap`: along a surjective `algebraMap R S`, every bijective
  `R`-linear map to an `S`-module is a base-change map.
* `LinearMap.existsUnique_comp_subtype_liftBaseChange_eq_iff`: the square with extended
  inclusions characterizes restriction to submodules.
* `LinearMap.liftBaseChange_comp_baseChange`: naturality of the induced map `S ⊗[R] M → N`.
* `LinearMap.liftBaseChange_pi_injective_iff`: injectivity of the induced map on finite products.
* `LinearMap.liftBaseChange_injective_iff_of_isLocalization`, `LinearMap.liftBaseChange_injective`:
  characterization of injectivity of `f.liftBaseChange K` for a localization `K = S⁻¹R`, and in
  particular preservation of injectivity without a full-span hypothesis.
* `IsBaseChange.span_range_eq_top`: the image of a base change map spans its target over `R'`.
* `IsBaseChange.span_image_eq_map_baseChange`: the span of the image of a submodule under a base
  change map is its extension of scalars.
* `IsBaseChange.equiv_baseChange_lsmul`: `hf.equiv` carries the extension of a scalar action to the
  corresponding scalar action on the target.
* `IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span`: the two injectivity conditions
  and the span condition characterizing a restriction that is a base change.
* `IsBaseChange.cancelBaseChange`: for a base change `f : M → M'` along `R → R'`, a semiring `B`
  over `R` and `R'`, and a `B`-module `P`, the `B`-linear isomorphism `P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M`
  sending `p ⊗ f m` to `p ⊗ m`.
* `IsBaseChange.cancelBaseChange_tensorProduct_isBaseChange`: cancelling the canonical map
  `m ↦ 1 ⊗ m` gives Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`.
* `IsBaseChange.cancelBaseChange_ofEquiv`: cancelling a linear equivalence over unchanged
  scalars tensors its inverse with the identity on `P`.
* `IsBaseChange.cancelBaseChange_self`: over `R'` itself, cancelling `f` is the unit isomorphism
  `R' ⊗[R'] M' ≃ M'` followed by `hf.equiv⁻¹`.
* `IsBaseChange.map_cancelBaseChange_baseChange_span`: cancelling `f` carries the extension to an
  `R'`-algebra `C` of the span of `f(P)` onto the extension of `P` to `C`.
* `IsBaseChange.cancelBaseChange_trans_cancelBaseChange`: cancelling two successive base changes
  is cancelling the composite base change.
* `Algebra.IsPushout.map_range_lTensor`: under `N ⊗[R] A ≃ B ⊗[S] N`, the image of
  `N ⊗[R] range (algebraMap R A)` corresponds to the image of `n ↦ 1 ⊗ n`.
* `IsBaseChange.of_restrictScalars`: if `m ↦ 1 ⊗ m` exhibits `S' ⊗[S] M` as the base change to `R'`
  of the underlying `R`-module of `M`, an `S`-linear map from `M` that is a base change to `R'` is
  also a base change to `S'`.
* `IsBaseChange.restrictScalars_of_isPushout`: along a pushout `S' = S ⊗[R] R'`, a base change
  from `S` to `S'` is also a base change from `R` to `R'`.
* `IsBaseChange.tensorEquivOfIsPushout`, `IsBaseChange.tensorEquivOfIsPushout_tmul`: along a
  pushout `S' = S ⊗[R] R'`, for base changes `f : X → X'` from `S` and `g : Y → Y'` from `R'` to
  `S'`, the isomorphism `X' ⊗[S'] Y' ≃ X ⊗[R] Y` sending `f x ⊗ g y` to `x ⊗ y`.
* `IsBaseChange.tensorProduct_induction`: induction on `P ⊗[R'] M'` over the tensors `p ⊗ f m` for
  any `R'`-module `P`.
* `IsBaseChange.cancelBaseChange_lTensor`: `cancelBaseChange` is natural in maps between base
  changes.
* `IsBaseChange.restrictScalars_cancelBaseChange`: for an additive group `P`, `cancelBaseChange`
  restricted to `R'`-linearity is Mathlib's `IsBaseChange.tensorEquiv`.
* `IsBaseChange.liftₛₗ`, `IsBaseChange.liftₛₗ_apply`, `IsBaseChange.eq_liftₛₗ_iff`: extending a
  `γ`-semilinear map along a base change `IsBaseChange R' h` to a `γ'`-semilinear map characterized
  by its values on the image of `h`.
* `IsBaseChange.bijective_of_bijective`: a semilinear map between base changes that extends a
  bijective semilinear map is bijective, if the scalars change along a bijection upstairs and a
  surjection downstairs.
* `IsBaseChange.finitePow_equiv_one_tmul_smul`: the identification `S ⊗[R] Aᶥ ≃ Bᶥ` is compatible
  with `φ : A → B`.
* `IsBaseChange.exists_restrictScalars_eq_baseChange`: a map `Aᵏ → M` has a `B`-linear base
  change `Bᵏ → N`.
* `IsBaseChange.projective_and_finite_of_equiv`: the base change `N` of a finitely generated
  projective `A`-module `M` is finitely generated and projective over `B`.
-/

public section

open scoped TensorProduct

section Basis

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

/-- Let `T` be a submonoid of `S` and `B` the localization of an `S`-algebra `A` at the image of
`T`. An `A`-linear map from an `A`-module to a `B`-module that sends a basis over `A` to a basis
over `B` is, over `S`, a localization at `T`. -/
theorem Module.Basis.isLocalizedModule_of_map_basis
    {S A B M N ι : Type*} [CommSemiring S] [CommSemiring A] [CommSemiring B] [Algebra S A]
    [Algebra A B] (T : Submonoid S) [IsLocalization (Algebra.algebraMapSubmonoid A T) B]
    [AddCommMonoid M] [Module A M] [Module S M] [IsScalarTower S A M]
    [AddCommMonoid N] [Module A N] [Module B N] [Module S N] [IsScalarTower A B N]
    [IsScalarTower S A N] (c : Basis ι A M) (b : Basis ι B N) (f : M →ₗ[A] N)
    (h : ∀ i, f (c i) = b i) : IsLocalizedModule T (f.restrictScalars S) :=
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid A T) f :=
    (isLocalizedModule_iff_isBaseChange (Algebra.algebraMapSubmonoid A T) B f).2 <|
      c.isBaseChange_of_map_basis b f h
  IsLocalizedModule.restrictScalars T f

/-- A form of `Module.Basis.isLocalizedModule_of_map_basis` without scalar towers, for modules
that already carry actions of `S` (for instance a second, unrelated one through `A`). Let `B` be
the localization of `A` at the image of a submonoid `T` under a ring map `g : S →+* A`, and let `S`
act on an `A`-module `M` and a `B`-module `N` through `g`. An `S`-linear map `M → N` that is
semilinear over `A → B` and sends a basis over `A` to a basis over `B` is a localization at `T`. -/
theorem Module.Basis.isLocalizedModule_of_map_basis_of_smul_eq
    {S A B M N ι : Type*} [CommSemiring S] [CommSemiring A] [CommSemiring B] [Algebra A B]
    (g : S →+* A) (T : Submonoid S) [IsLocalization (T.map g) B]
    [AddCommMonoid M] [Module A M] [Module S M] [AddCommMonoid N] [Module B N] [Module S N]
    (hM : ∀ (r : S) (x : M), r • x = g r • x)
    (hN : ∀ (r : S) (x : N), r • x = algebraMap A B (g r) • x)
    (c : Basis ι A M) (b : Basis ι B N) (f : M →ₗ[S] N)
    (hf : ∀ (r : A) (x : M), f (r • x) = algebraMap A B r • f x) (h : ∀ i, f (c i) = b i) :
    IsLocalizedModule T f := by
  let : Algebra S A := g.toAlgebra
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower S A M := .of_algebraMap_smul fun r x ↦ (hM r x).symm
  have : IsScalarTower S A N := .of_algebraMap_smul fun r x ↦ (hN r x).symm
  -- `Algebra.algebraMapSubmonoid A T` is `T.map (algebraMap S A)`, and `algebraMap S A` is `g`.
  have : IsLocalization (Algebra.algebraMapSubmonoid A T) B := ‹IsLocalization (T.map g) B›
  exact c.isLocalizedModule_of_map_basis T b { f with map_smul' := hf } h

end Basis

section Basic

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- **Base change commutes with tensor products.** If `f` and `g` exhibit `N` and `N'` as base
changes of `M` and `M'` along `R → S`, then `m ⊗ m' ↦ f m ⊗ g m'` exhibits `N ⊗[S] N'` as the
base change of `M ⊗[R] M'`. -/
theorem IsBaseChange.tensorProduct {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
    {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} (hf : IsBaseChange S f) (hg : IsBaseChange S g) :
    IsBaseChange S (TensorProduct.mapOfCompatibleSMul S R R N N' ∘ₗ TensorProduct.map f g) := by
  refine IsBaseChange.of_equiv
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S M M').trans
      (TensorProduct.congr hf.equiv hg.equiv)) fun x ↦ ?_
  induction x with
  | tmul m m' => simp [IsBaseChange.equiv_tmul]
  | add x y hx hy => simp_all [TensorProduct.tmul_add]

/-- The equivalence `hf.equiv : S ⊗[R] M ≃ₗ[S] N` of a base change `f` is the induced `S`-linear
map `f.liftBaseChange S`, as in Mathlib's `IsTensorProduct.equiv_toLinearMap`. -/
@[simp]
theorem IsBaseChange.equiv_toLinearMap {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    hf.equiv.toLinearMap = f.liftBaseChange S := by
  ext
  simp [IsBaseChange.equiv_tmul]

/-- If `f` exhibits `N` as the base change of `M` along `R → S`, then the induced `S`-linear map
`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is bijective, since it is the equivalence `hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_bijective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Bijective (f.liftBaseChange S) := by
  rw [← hf.equiv_toLinearMap]
  exact hf.equiv.bijective

/-- A linear map `f` exhibits `N` as the base change of `M` along `R → S` exactly when the induced
`S`-linear map `f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is bijective. -/
theorem IsBaseChange.iff_liftBaseChange_bijective {f : M →ₗ[R] N} :
    IsBaseChange S f ↔ Function.Bijective (f.liftBaseChange S) :=
  ⟨IsBaseChange.liftBaseChange_bijective, fun h ↦
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) fun x ↦ by simp⟩

/-- **Comparison of two base changes.** If `f : M →ₗ[R] N` exhibits `N` as the base change of `M`
along `R → S`, then an `S`-linear map `φ : N →ₗ[S] N'` with `φ ∘ f = g` is bijective if and only
if `g` also exhibits `N'` as the base change of `M` along `R → S`. -/
theorem IsBaseChange.bijective_iff_of_comp_eq {N' : Type*} [AddCommMonoid N'] [Module R N']
    [Module S N'] [IsScalarTower R S N'] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {g : M →ₗ[R] N'} (φ : N →ₗ[S] N') (h : ∀ m, φ (f m) = g m) :
    Function.Bijective φ ↔ IsBaseChange S g := by
  have hcomp : φ.restrictScalars R ∘ₗ f = g := LinearMap.ext h
  rw [IsBaseChange.iff_liftBaseChange_bijective, ← hcomp, ← LinearMap.comp_liftBaseChange,
    LinearMap.coe_comp, Function.Bijective.of_comp_iff _ hf.liftBaseChange_bijective]

/-- Let `f : M →ₗ[R] N` exhibit `N` as the base change of `M` along `R → S`. If an `S`-linear map
`φ` on `N` satisfies `φ (f m) = c m • t` for an `R`-linear map `c : M →ₗ[R] S` and a fixed `t`, then
under `hf.equiv : S ⊗[R] M ≃ₗ[S] N` it is `x ↦ c.liftBaseChange S x • t`. -/
theorem IsBaseChange.apply_equiv_eq_liftBaseChange_smul {P : Type*} [AddCommMonoid P] [Module S P]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) (φ : N →ₗ[S] P) (c : M →ₗ[R] S) (t : P)
    (h : ∀ m, φ (f m) = c m • t) (x : S ⊗[R] M) :
    φ (hf.equiv x) = c.liftBaseChange S x • t := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul s m =>
    rw [IsBaseChange.equiv_tmul, map_smul, h, LinearMap.liftBaseChange_tmul, smul_assoc]

/-- If `f` exhibits `N` as the base change of `M` along `R → S`, then the induced `S`-linear map
`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is injective, since it is the equivalence `hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_injective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Injective (f.liftBaseChange S) :=
  hf.liftBaseChange_bijective.1

/-- When the induced map `f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is injective (for instance, when
`IsBaseChange S f`), `f` is injective if and only if the scalar-unit map `m ↦ 1 ⊗ m` is
injective. -/
theorem LinearMap.injective_iff_tensorProduct_mk_injective {f : M →ₗ[R] N}
    (hf : Function.Injective (f.liftBaseChange S)) :
    Function.Injective f ↔ Function.Injective (TensorProduct.mk R S M 1) := by
  have h : ⇑(f.liftBaseChange S) ∘ ⇑(TensorProduct.mk R S M 1) = ⇑f :=
    funext (f.liftBaseChange_one_tmul S)
  rw [← h, hf.of_comp_iff]

/-- A bijective `R`-linear map `f : M →ₗ[R] N` into an `S`-module exhibits `N` as the base change
of `M` to `S` if and only if the `R`- and `S`-actions satisfy
`TensorProduct.CompatibleSMul R S S N` (for instance, when `algebraMap R S` is surjective or `S`
is a localization of `R`). -/
theorem IsBaseChange.iff_compatibleSMul_of_bijective {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    IsBaseChange S f ↔ TensorProduct.CompatibleSMul R S S N := by
  -- Transport along `f` reduces the base-change question to the identity on `N`.
  rw [IsBaseChange.iff_of_equiv_comm (f' := LinearMap.id) (LinearEquiv.ofBijective f hf)
    (LinearEquiv.refl S N) (by ext; simp)]
  refine ⟨fun h ↦ ⟨fun s s' n ↦ h.equiv.injective ?_⟩, fun _ ↦
    IsBaseChange.of_equiv (TensorProduct.lidOfCompatibleSMul R S N)
      fun n ↦ by simp [TensorProduct.lidOfCompatibleSMul_tmul]⟩
  simp only [h.equiv_tmul, LinearMap.id_apply, smul_eq_mul, mul_smul, smul_comm s s']

/-- **Base change along a surjection.** If `algebraMap R S` is surjective, every bijective
`R`-linear map `f : M → N` to an `S`-module exhibits `N` as the base change of `M` to `S`. -/
theorem IsBaseChange.of_surjective_algebraMap (hS : Function.Surjective (algebraMap R S))
    {f : M →ₗ[R] N} (hf : Function.Bijective f) : IsBaseChange S f :=
  (IsBaseChange.iff_compatibleSMul_of_bijective hf).mpr
    (TensorProduct.CompatibleSMul.of_algebraMap_surjective S N hS)

end Basic

section LiftBaseChange

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- The base change of `f` followed by the map induced by `h₂` is the map induced by `h₁` followed
by `f'`, whenever `h₂ ∘ f = f' ∘ h₁`. -/
theorem LinearMap.liftBaseChange_comp_baseChange {M₁ M₂ N₁ N₂ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R M₁] [Module R M₂] [Module R N₁] [Module R N₂]
    [Module S N₁] [Module S N₂] [IsScalarTower R S N₁] [IsScalarTower R S N₂]
    {h₁ : M₁ →ₗ[R] N₁} {h₂ : M₂ →ₗ[R] N₂} {f : M₁ →ₗ[R] M₂} {f' : N₁ →ₗ[S] N₂}
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) :
    (h₂.liftBaseChange S).comp (f.baseChange S) = f'.comp (h₁.liftBaseChange S) := by
  rw [← liftBaseChange_comp, comm, ← comp_liftBaseChange]

/-- The square with the scalar extensions of two submodule inclusions determines
a unique map between the submodules exactly when the original map preserves them. -/
theorem LinearMap.existsUnique_comp_subtype_liftBaseChange_eq_iff {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module S M] [Module S N]
    [IsScalarTower R S M] [IsScalarTower R S N] (f : M →ₗ[S] N)
    (P : Submodule R M) (Q : Submodule R N) :
    (∃! g : P →ₗ[R] Q, f.comp (P.subtype.liftBaseChange S) =
      (Q.subtype.liftBaseChange S).comp (g.baseChange S)) ↔ ∀ m ∈ P, f m ∈ Q := by
  have eval (g : P →ₗ[R] Q) (hg : f.comp (P.subtype.liftBaseChange S) =
      (Q.subtype.liftBaseChange S).comp (g.baseChange S)) (m : P) : (g m : N) = f m := by
    simpa using (LinearMap.congr_fun hg ((1 : S) ⊗ₜ m)).symm
  constructor
  · rintro ⟨g, hg, -⟩ m hm
    rw [← eval g hg ⟨m, hm⟩]
    exact (g ⟨m, hm⟩).property
  · intro hf
    let g : P →ₗ[R] Q := (f.restrictScalars R).restrict fun m hm ↦ by
      rw [LinearMap.restrictScalars_apply]
      exact hf m hm
    have hg (m : P) : (g m : N) = f m := by
      simp only [g, LinearMap.coe_restrict_apply, LinearMap.restrictScalars_apply]
    refine ⟨g, ?_, fun h hh ↦ LinearMap.ext fun m ↦ Subtype.ext ((eval h hh m).trans (hg m).symm)⟩
    apply Eq.symm
    apply LinearMap.liftBaseChange_comp_baseChange
    simp only [g, LinearMap.subtype_comp_restrict, LinearMap.domRestrict]

/-- The map `S ⊗[R] (∀ i, M i) → ∀ i, N i` induced by a finite product of maps `f i : M i → N i` is
injective if and only if each `S ⊗[R] M i → N i` is. -/
theorem LinearMap.liftBaseChange_pi_injective_iff {ι : Type*} [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (M i)]
    [∀ i, Module R (N i)] [∀ i, Module S (N i)] [∀ i, IsScalarTower R S (N i)]
    (f : ∀ i, M i →ₗ[R] N i) :
    Function.Injective ((LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S) ↔
      ∀ i, Function.Injective ((f i).liftBaseChange S) := by
  classical
  cases nonempty_fintype ι
  have h : (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S =
      (LinearMap.pi fun i ↦ (f i).liftBaseChange S ∘ₗ LinearMap.proj i) ∘ₗ
        (TensorProduct.piRight R S S M).toLinearMap := by
    ext x i
    simp
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Injective.of_comp_iff' _ (TensorProduct.piRight R S S M).bijective]
  exact Pi.map_injective

end LiftBaseChange

section Localization

variable {R K M V : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a localization `K = S⁻¹R`, the map `K ⊗[R] M →ₗ[K] V` induced by `f : M →ₗ[R] V` is
injective if and only if every pair of elements with the same image under `f` is identified by
some `s ∈ S`. -/
theorem LinearMap.liftBaseChange_injective_iff_of_isLocalization (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] :
    Function.Injective (f.liftBaseChange K) ↔
      ∀ x y, f x = f y → ∃ s : S, s • x = s • y := by
  refine ⟨fun hf x y h ↦ ?_, fun hf ↦ ?_⟩
  · exact (IsLocalizedModule.eq_iff_exists S (TensorProduct.mk R K M 1)).mp
      (hf (by simpa using h))
  · refine IsLocalizedModule.injective_of_map_eq S (TensorProduct.mk R K M 1)
      (g := (f.liftBaseChange K).restrictScalars R) fun h ↦ ?_
    exact (IsLocalizedModule.eq_iff_exists S (TensorProduct.mk R K M 1)).mpr
      (hf _ _ (by simpa using h))

/-- For a localization `K = S⁻¹R`, extension of an injective `R`-linear map into a `K`-module
remains injective. Neither freeness, finite generation nor a full-span hypothesis is needed. -/
theorem LinearMap.liftBaseChange_injective (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] (hf : Function.Injective f) : Function.Injective (f.liftBaseChange K) :=
  (f.liftBaseChange_injective_iff_of_isLocalization S).mpr fun _ _ h ↦ ⟨1, by simp [hf h]⟩

end Localization

namespace IsBaseChange

section Span

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] {f : M →ₗ[R] M'}

/-- The image of a base change map `f : M →ₗ[R] M'` spans `M'` over the extended scalars `R'`. -/
theorem span_range_eq_top (hf : IsBaseChange R' f) :
    Submodule.span R' (Set.range f) = ⊤ := by
  rw [← LinearMap.coe_range, ← LinearMap.range_liftBaseChange, LinearMap.range_eq_top]
  exact hf.liftBaseChange_bijective.2

/-- For a base change `f : M → M'` along `R → R'`, the `R'`-span of the image of an `R`-submodule
`P` of `M` is the image of its extension of scalars `R' ⊗ P` under the identification
`R' ⊗[R] M ≃ M'`. -/
theorem span_image_eq_map_baseChange (hf : IsBaseChange R' f) (P : Submodule R M) :
    Submodule.span R' (f '' P) = (P.baseChange R').map hf.equiv.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  exact Set.image_congr fun m _ ↦ by simp

/-- Let `f : M → M'` be a base change along `R → R'`, and let the action of `b : B` on `M`
correspond under `f` to that of `b' : B'` on `M'`. The equivalence `R' ⊗[R] M ≃ M'` carries the
extension of scalars of the action of `b` to the action of `b'`. -/
theorem equiv_baseChange_lsmul {B B' : Type*} [Semiring B] [Algebra R B] [Module B M]
    [IsScalarTower R B M] [Semiring B'] [Algebra R' B'] [Module B' M'] [IsScalarTower R' B' M']
    (hf : IsBaseChange R' f) {b : B} {b' : B'} (h : ∀ m, f (b • m) = b' • f m)
    (y : R' ⊗[R] M) :
    hf.equiv ((Algebra.lsmul R R M b).baseChange R' y) = b' • hf.equiv y := by
  have hc := LinearMap.liftBaseChange_comp_baseChange R' (h₁ := f) (h₂ := f)
    (f := Algebra.lsmul R R M b) (f' := Algebra.lsmul R' R' M' b') (LinearMap.ext h)
  rw [← hf.equiv_toLinearMap] at hc
  exact LinearMap.congr_fun hc y

/-- A restriction `g : P → Q` of `f` is a base change exactly when tensoring preserves the
inclusion of `P` into `M`, the induced comparison `R' ⊗[R] M → M'` is injective on the extended
submodule `P`, and `f(P)` spans `Q`. Along `ℤ → ℤ ⧸ 2ℤ`, the restriction `2ℤ → 0` spans but
tensoring kills the inclusion. -/
theorem restrict_iff_injective_and_injOn_and_eq_span {P : Submodule R M} {Q : Submodule R' M'}
    {g : P →ₗ[R] Q} (hg : ∀ x, (g x : M') = f x) :
    IsBaseChange R' g ↔ Function.Injective (P.subtype.lTensor R') ∧
      Set.InjOn (f.liftBaseChange R') (P.baseChange R') ∧ Q = Submodule.span R' (f '' P) := by
  rw [IsBaseChange.iff_liftBaseChange_bijective, Function.Bijective, ← and_assoc]
  refine and_congr ?_ ?_
  · have comm : f ∘ₗ P.subtype = Q.subtype.restrictScalars R ∘ₗ g := by ext x; simp [hg]
    have hr : Set.range (P.subtype.baseChange R') = P.baseChange R' := by
      rw [← LinearMap.coe_range, LinearMap.range_baseChange, Submodule.range_subtype]
    rw [← Q.injective_subtype.of_comp_iff, ← LinearMap.coe_comp,
      ← LinearMap.liftBaseChange_comp_baseChange R' comm, LinearMap.coe_comp,
      ← hr, LinearMap.baseChange_eq_lTensor]
    exact ⟨fun h ↦ ⟨h.of_comp, h.injOn_range⟩, fun ⟨hi, hj⟩ ↦
      (Set.InjOn.injective_iff _ hj subset_rfl).2 hi⟩
  · have him : Subtype.val '' Set.range g = f '' P := by
      rw [← Set.range_comp, Set.image_eq_range]
      exact congrArg Set.range (funext hg)
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range,
      ← Submodule.span_val_image_eq_iff, him, eq_comm]

end Span

section CancelBaseChange

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- For a base change `f : M → M'` along `R → R'`, a semiring `B` over `R` and `R'`, and a
`B`-module `P`, the `B`-linear isomorphism `P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M` sending `p ⊗ f m` to
`p ⊗ m` (`IsBaseChange.cancelBaseChange_tmul`). For `M' = R' ⊗[R] M` with `f m = 1 ⊗ₜ m` it is
Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`
(`IsBaseChange.cancelBaseChange_tensorProduct_isBaseChange`). For an additive group `P`, its
restriction to `R'`-linearity is Mathlib's `IsBaseChange.tensorEquiv`
(`IsBaseChange.restrictScalars_cancelBaseChange`). -/
noncomputable def cancelBaseChange : P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B P) hf.equiv.symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' B P M)

variable {P}

@[simp]
theorem cancelBaseChange_tmul (p : P) (m : M) : hf.cancelBaseChange B P (p ⊗ₜ f m) = p ⊗ₜ m := by
  simp [cancelBaseChange]

@[simp]
theorem cancelBaseChange_symm_tmul (p : P) (m : M) :
    (hf.cancelBaseChange B P).symm (p ⊗ₜ m) = p ⊗ₜ f m :=
  (LinearEquiv.symm_apply_eq _).2 (hf.cancelBaseChange_tmul B p m).symm

-- The inverse has domain `P ⊗[R] M`, where we can test equality on arbitrary pure tensors.
private theorem cancelBaseChange_eq_of_symm_tmul (e : P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M)
    (h : ∀ (p : P) (m : M), e.symm (p ⊗ₜ m) = p ⊗ₜ f m) :
    hf.cancelBaseChange B P = e := by
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.toLinearMap_inj.mp
  ext p m
  simp [h]

variable (P) in
/-- Cancelling the canonical map `m ↦ 1 ⊗ₜ m` recovers Mathlib's cancellation equivalence. -/
@[simp]
theorem cancelBaseChange_tensorProduct_isBaseChange :
    (TensorProduct.isBaseChange R M R').cancelBaseChange B P =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R R' B P M := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp

/-- Over `R'` itself, cancelling `f` is the unit isomorphism `R' ⊗[R'] M' ≃ M'` followed by the
inverse of `hf.equiv : R' ⊗[R] M ≃ M'`. -/
theorem cancelBaseChange_self :
    hf.cancelBaseChange R' R' = (TensorProduct.lid R' M').trans hf.equiv.symm := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp [TensorProduct.smul_tmul']

end CancelBaseChange

section CancelBaseChangeSpan

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)

-- Simplify the whole map before `Submodule.baseChange_span` rewrites its argument.
/-- Let `f : M → M'` be a base change along `R → R'` and `C` an `R'`-algebra. Cancelling `f`
carries the extension to `C` of the span of `f(P)` onto the extension of `P` to `C`. -/
@[simp↓]
theorem map_cancelBaseChange_baseChange_span (P : Submodule R M) (C : Type*) [Semiring C]
    [Algebra R C] [Algebra R' C] [IsScalarTower R R' C] :
    ((Submodule.span R' (f '' P)).baseChange C).map (hf.cancelBaseChange C C).toLinearMap =
      P.baseChange C := by
  rw [Submodule.baseChange_span, Submodule.map_span, Submodule.baseChange_eq_span,
    Submodule.map_coe, ← Set.image_comp, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ ↦ by simp

end CancelBaseChangeSpan

/-- Over unchanged scalars, cancellation tensors the inverse equivalence with the identity. -/
@[simp]
theorem cancelBaseChange_ofEquiv {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) (B P : Type*) [Semiring B] [Algebra R B]
    [AddCommMonoid P] [Module R P] [Module B P] [IsScalarTower R B P] :
    (IsBaseChange.ofEquiv e).cancelBaseChange B P =
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B P) e.symm := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp

section CancelBaseChangeTrans

variable {R R' R'' M M' M'' : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring R'']
  [Algebra R R'] [Algebra R' R''] [Algebra R R''] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  [AddCommMonoid M''] [Module R'' M''] [Module R' M''] [Module R M''] [IsScalarTower R' R'' M'']
  [IsScalarTower R R'' M''] [IsScalarTower R R' M''] {f : M →ₗ[R] M'} {g : M' →ₗ[R'] M''}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R'' g)
  (hgf : IsBaseChange R'' (g.restrictScalars R ∘ₗ f))
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B] [Algebra R'' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module R'' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R' R'' P] [IsScalarTower R R'' P]
  [IsScalarTower R B P] [IsScalarTower R' B P] [IsScalarTower R'' B P]

/-- **`cancelBaseChange` is transitive.** For base changes `f : M → M'` along `R → R'` and
`g : M' → M''` along `R' → R''`, cancelling `g` and then `f` is cancelling `g ∘ f`: both send
`p ⊗ g (f m)` to `p ⊗ m`. -/
theorem cancelBaseChange_trans_cancelBaseChange :
    (hg.cancelBaseChange B P).trans (hf.cancelBaseChange B P) = hgf.cancelBaseChange B P := by
  symm
  apply cancelBaseChange_eq_of_symm_tmul
  simp [LinearEquiv.trans_symm]

end CancelBaseChangeTrans

section OfRestrictScalars

variable {R S R' S' M N : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring R']
  [CommSemiring S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
  [IsScalarTower R S S'] [IsScalarTower R R' S']
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [Module R' N] [Module S' N]
  [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R S N] [IsScalarTower R R' N]
  {f : M →ₗ[S] N}

/-- **Extending the scalars of a base change.** Suppose that `m ↦ 1 ⊗ m` exhibits `S' ⊗[S] M` as the
base change of `M`, viewed as an `R`-module, to `R'`; this holds if `S' = S ⊗[R] R'`
(`IsBaseChange.restrictScalars_of_isPushout`). If the `S`-linear map `f : M → N` to an `S'`-module
exhibits `N` as the base change of the `R`-module `M` to `R'`, then `f` exhibits `N` as the base
change of the `S`-module `M` to `S'`. -/
theorem of_restrictScalars
    (h : IsBaseChange R' ((TensorProduct.mk S S' M 1).restrictScalars R))
    (hf : IsBaseChange R' (f.restrictScalars R)) : IsBaseChange S' f := by
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  exact (h.bijective_iff_of_comp_eq ((f.liftBaseChange S').restrictScalars R')
    fun m ↦ by simp).2 hf

end OfRestrictScalars

section Pushout

variable {R S R' S' : Type*} [CommSemiring R] [CommRing S] [CommSemiring R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']

section PushoutRestrictScalars

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [Module R' N] [Module S' N]
  [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R S N] [IsScalarTower R R' N]
  {f : M →ₗ[S] N}

/-- **Base change along a pushout.** If `S' = S ⊗[R] R'` and `f : M → N` exhibits `N` as the base
change of the `S`-module `M` to `S'`, then `f` also exhibits `N` as the base change of `M`, viewed
as an `R`-module, to `R'`: both are `M ⊗[R] R'`. -/
theorem restrictScalars_of_isPushout (hf : IsBaseChange S' f) :
    IsBaseChange R' (f.restrictScalars R) := by
  have : Algebra.IsPushout R R' S S' := .symm inferInstance
  refine .of_equiv ((Algebra.IsPushout.cancelBaseChange R R' S S' M).symm ≪≫ₗ
    hf.equiv.restrictScalars R') fun x => ?_
  simp [IsBaseChange.equiv_tmul]

end PushoutRestrictScalars

section PushoutTensorEquiv

variable {X X' Y Y' : Type*} [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
  [AddCommMonoid X'] [Module R X'] [Module S X'] [Module R' X'] [Module S' X']
  [IsScalarTower S S' X'] [IsScalarTower R' S' X'] [IsScalarTower R S X'] [IsScalarTower R R' X']
  [IsScalarTower R S' X']
  [AddCommMonoid Y] [Module R Y] [Module R' Y] [IsScalarTower R R' Y]
  [AddCommMonoid Y'] [Module R' Y'] [Module S' Y'] [IsScalarTower R' S' Y']
  {f : X →ₗ[S] X'} {g : Y →ₗ[R'] Y'}

variable (R) in
/-- **Tensor products of base changes along a pushout.** Let `S' = S ⊗[R] R'`. If `f : X → X'`
exhibits `X'` as the base change of an `S`-module `X` to `S'`, and `g : Y → Y'` exhibits `Y'` as
the base change of an `R'`-module `Y` to `S'`, then `X' ⊗[S'] Y' ≃ X ⊗[R] Y`, sending
`f x ⊗ g y` to `x ⊗ y` (`tensorEquivOfIsPushout_tmul`). -/
noncomputable def tensorEquivOfIsPushout (hf : IsBaseChange S' f) (hg : IsBaseChange S' g) :
    X' ⊗[S'] Y' ≃ₗ[R] X ⊗[R] Y :=
  ((hg.cancelBaseChange S' X').restrictScalars R) ≪≫ₗ
    ((TensorProduct.comm R' X' Y).restrictScalars R) ≪≫ₗ
    (((restrictScalars_of_isPushout (R' := R') hf).cancelBaseChange R' Y).restrictScalars R) ≪≫ₗ
    TensorProduct.comm R Y X

@[simp]
theorem tensorEquivOfIsPushout_tmul (hf : IsBaseChange S' f) (hg : IsBaseChange S' g)
    (x : X) (y : Y) :
    tensorEquivOfIsPushout R hf hg (f x ⊗ₜ g y) = x ⊗ₜ y := by
  have h := (restrictScalars_of_isPushout (R := R) (R' := R') hf).cancelBaseChange_tmul R' y x
  rw [LinearMap.restrictScalars_apply] at h
  simp [tensorEquivOfIsPushout, h]

@[simp]
theorem tensorEquivOfIsPushout_symm_tmul (hf : IsBaseChange S' f) (hg : IsBaseChange S' g)
    (x : X) (y : Y) :
    (tensorEquivOfIsPushout R hf hg).symm (x ⊗ₜ y) = f x ⊗ₜ g y :=
  (LinearEquiv.symm_apply_eq _).2 (tensorEquivOfIsPushout_tmul hf hg x y).symm

end PushoutTensorEquiv

end Pushout

section Induction

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (P : Type*) [AddCommMonoid P] [Module R' P]

include hf in
/-- **Induction on `P ⊗[R'] M'` for a base change `M'` of `M`.** A property of the elements of
`P ⊗[R'] M'` which is closed under addition holds as soon as it holds on the tensors `p ⊗ f m`,
since `M'` is generated over `R'` by the image of `f`. -/
@[elab_as_elim]
theorem tensorProduct_induction {motive : P ⊗[R'] M' → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ (p : P) (m : M), motive (p ⊗ₜ f m)) (x : P ⊗[R'] M') : motive x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul p m' =>
    induction m' using hf.inductionOn generalizing p with
    | tmul m => exact tmul p m
    | smul s n h => rw [← TensorProduct.smul_tmul]; exact h _
    | add n₁ n₂ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add _ _ (h₁ p) (h₂ p)

end Induction

section CancelBaseChangeLTensor

variable {R R' M M' N N' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M']
  [IsScalarTower R R' M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R' N']
  [Module R N'] [IsScalarTower R R' N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R' g)
  (B : Type*) {P : Type*} [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- **Naturality of `IsBaseChange.cancelBaseChange`.** Let `φ : M → N` and `φ' : M' → N'` be
compatible with base changes `f : M → M'` and `g : N → N'`, that is `φ' ∘ f = g ∘ φ`. Then
cancelling `g` after applying `φ'` on the right factor of `P ⊗[R'] M'` agrees with applying `φ`
on the right factor after cancelling `f`. -/
theorem cancelBaseChange_lTensor {φ : M →ₗ[R] N} {φ' : M' →ₗ[R'] N'}
    (comm : φ'.restrictScalars R ∘ₗ f = g ∘ₗ φ) (x : P ⊗[R'] M') :
    hg.cancelBaseChange B P (φ'.lTensor P x) = φ.lTensor P (hf.cancelBaseChange B P x) := by
  induction x using hf.tensorProduct_induction P with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p m =>
    have hm : φ' (f m) = g (φ m) := by
      simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] using
        LinearMap.congr_fun comm m
    rw [LinearMap.lTensor_tmul, hm, cancelBaseChange_tmul, cancelBaseChange_tmul,
      LinearMap.lTensor_tmul]

end CancelBaseChangeLTensor

section TensorEquiv

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommGroup P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- For an additive group `P`, `IsBaseChange.cancelBaseChange` restricted to `R'`-linearity is
Mathlib's `IsBaseChange.tensorEquiv`. -/
theorem restrictScalars_cancelBaseChange :
    (hf.cancelBaseChange B P).restrictScalars R' = hf.tensorEquiv P := by
  refine LinearEquiv.ext fun x ↦ ?_
  induction x using hf.tensorProduct_induction P with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul p m => simp [tensorEquiv, hf.equiv_symm_apply]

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

/-- Let `W` and `W'` be the base changes of `M` and `M'` along `R → F` and `R' → F'`, and let
`Θ : W → W'` extend a bijective map `θ : M → M'`. If `θ` is semilinear along a surjective ring
homomorphism `ρ` and `Θ` is semilinear along a compatible bijective ring homomorphism `τ`, then `Θ`
is bijective. -/
theorem bijective_of_bijective {R R' F F' M M' W W' : Type*} [CommSemiring R] [CommSemiring R']
    [CommSemiring F] [CommSemiring F'] [Algebra R F] [Algebra R' F']
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R' M']
    [AddCommMonoid W] [Module R W] [Module F W] [IsScalarTower R F W]
    [AddCommMonoid W'] [Module R' W'] [Module F' W'] [IsScalarTower R' F' W']
    {f : M →ₗ[R] W} (hf : IsBaseChange F f) {f' : M' →ₗ[R'] W'} (hf' : IsBaseChange F' f')
    {ρ : R →+* R'} (hρ : Function.Surjective ρ) {τ : F →+* F'} (hτb : Function.Bijective τ)
    (hτ : ∀ r, τ (algebraMap R F r) = algebraMap R' F' (ρ r))
    {θ : M →ₛₗ[ρ] M'} (hθ : Function.Bijective θ) {Θ : W →ₛₗ[τ] W'}
    (hΘ : ∀ x, Θ (f x) = f' (θ x)) : Function.Bijective Θ := by
  obtain ⟨τ, rfl⟩ : ∃ e : F ≃+* F', (e : F →+* F') = τ :=
    ⟨.ofBijective τ hτb, RingHom.ext (RingEquiv.ofBijective_apply τ hτb)⟩
  simp only [RingHom.coe_coe] at hτ
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.of_ringEquiv_symm τ
  let e : M ≃+ M' := .ofBijective θ hθ
  have he (x : M) : e x = θ x := AddEquiv.ofBijective_apply ..
  -- The inverse of `Θ` extends the inverse of `θ`.
  let γ : R' →+* F := (τ.symm : F' →+* F).comp (algebraMap R' F')
  have : RingHomCompTriple (algebraMap R' F') (τ.symm : F' →+* F) γ := ⟨rfl⟩
  let G : M' →ₛₗ[γ] W :=
    { toFun x := f (e.symm x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' r x := by
        obtain ⟨r, rfl⟩ := hρ r
        have hγ : γ (ρ r) = algebraMap R F r := by simp [γ, RingEquiv.symm_apply_eq, hτ]
        have hr : e.symm (ρ r • x) = r • e.symm x := e.symm_apply_eq.2 <| by
          rw [he, map_smulₛₗ, ← he, e.apply_symm_apply]
        rw [hγ, algebraMap_smul, hr, map_smul] }
  let Ξ := hf'.liftₛₗ (τ.symm : F' →+* F) G
  have hΞ (x : M') : Ξ (f' x) = f (e.symm x) := hf'.liftₛₗ_apply (τ.symm : F' →+* F) G x
  have hl : Ξ ∘ₛₗ Θ = LinearMap.id := hf.algHom_ext _ _ fun x ↦ by simp [hΘ, hΞ, ← he]
  have hr : Θ ∘ₛₗ Ξ = LinearMap.id := hf'.algHom_ext _ _ fun x ↦ by simp [hΘ, hΞ, ← he]
  exact Function.bijective_iff_has_inverse.2 ⟨Ξ, LinearMap.congr_fun hl, LinearMap.congr_fun hr⟩

end LiftSemilinear

end IsBaseChange

open TensorProduct

open LinearMap in
/-- Under `N ⊗[R] A ≃ B ⊗[S] N`, the tensors with second factor in the image of `R`
generate exactly the image of `N`. -/
theorem Algebra.IsPushout.map_range_lTensor {R S A B N : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R S] [Algebra S B] [Algebra R B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (h : Algebra.IsPushout R S A B) :
    (range (AlgebraTensorModule.lTensor S N
      ((range (Algebra.linearMap R A)).subtype.restrictScalars R))).map
        ((h.out.cancelBaseChange S N).symm.trans (_root_.TensorProduct.comm S N B)).toLinearMap =
      range (TensorProduct.mk S B N 1) := by
  have hr : range (AlgebraTensorModule.lTensor S N
      ((range (Algebra.linearMap R A)).subtype.restrictScalars R)) =
      range (AlgebraTensorModule.lTensor S N (Algebra.linearMap R A)) := by
    apply Submodule.restrictScalars_injective R
    rw [← range_restrictScalars, ← range_restrictScalars,
      AlgebraTensorModule.restrictScalars_lTensor, AlgebraTensorModule.restrictScalars_lTensor,
      LinearMap.restrictScalars_self]
    exact (LinearMap.lTensor_range (Q := N) (g := Algebra.linearMap R A)).symm
  rw [hr, ← range_comp, ← (AlgebraTensorModule.rid R S N).symm.range_comp]
  congr 1
  ext n
  simp

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

variable {R₀ R₁ S₀ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁]
  [Algebra R₀ S₀]
variable {A : Type*} [CommRing A] [Algebra R₀ A]

variable (M : Type*) [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M]

/-- The comparison `baseChangeTensorEquiv` with the module over `S₀` taken to be `S₀` itself,
composed with the unit isomorphisms `(T ⊗[S₀] S₀) ≅ T`. -/
private def baseChangeTensorSelfEquiv :
    (R₁ ⊗[R₀] S₀) ⊗[R₁] M ≃ₗ[R₀] (A ⊗[R₀] S₀) ⊗[A] M :=
  (AlgebraTensorModule.congr (AlgebraTensorModule.rid S₀ (R₁ ⊗[R₀] S₀) _).symm
      (LinearEquiv.refl R₁ M)).restrictScalars R₀ ≪≫ₗ
    ((baseChangeTensorEquiv (A := R₁) (B := A) (M := S₀) (N := M)).symm.restrictScalars R₀) ≪≫ₗ
    (AlgebraTensorModule.congr (AlgebraTensorModule.rid S₀ (A ⊗[R₀] S₀) _)
      (LinearEquiv.refl A M)).restrictScalars R₀

private theorem baseChangeTensorSelfEquiv_smul [Algebra R₁ A] [IsScalarTower R₀ R₁ A]
    [IsScalarTower R₁ A M] (s : R₁ ⊗[R₀] S₀) (y : (R₁ ⊗[R₀] S₀) ⊗[R₁] M) :
    baseChangeTensorSelfEquiv M (s • y) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) s •
        baseChangeTensorSelfEquiv (A := A) M y := by
  simp only [baseChangeTensorSelfEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, map_smul, baseChangeTensorEquiv_symm_smul]

end Algebra.TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

/-- If powers of `g` kill the kernel of multiplication by `f` after tensoring with every
module over `R₁`, the same implication holds for their images modulo each extended ideal
after changing the intermediate base from `R₁` to `A`. -/
theorem exists_pow_map_mul_mem_map_of_universal_kernel
    {R₀ R₁ S₀ : Type*} {A : Type u} [CommRing R₀] [CommRing R₁]
    [CommRing A] [CommRing S₀] [Algebra R₀ R₁] [Algebra R₀ A]
    [Algebra R₁ A] [IsScalarTower R₀ R₁ A] [Algebra R₀ S₀]
    (f g : R₁ ⊗[R₀] S₀)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R₁ N]
      (x : (R₁ ⊗[R₀] S₀) ⊗[R₁] N), f • x = 0 → ∃ n : ℕ, g ^ n • x = 0)
    (I : Ideal A) (x : A ⊗[R₀] S₀) :
    let ι := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
    ι f * x ∈ I.map (algebraMap A _) → ∃ n : ℕ, (ι g) ^ n * x ∈ I.map (algebraMap A _) := by
  dsimp only
  let e := baseChangeTensorSelfEquiv (R₀ := R₀) (A := A) (S₀ := S₀) (R₁ := R₁) (A ⧸ I)
  set y := e.symm (x ⊗ₜ[A] (1 : A ⧸ I))
  intro hx
  have hy : f • y = 0 := by
    apply e.injective
    rw [baseChangeTensorSelfEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero,
      smul_tmul', smul_eq_mul, Ideal.tmul_one_eq_zero_iff_mem_map]
    exact hx
  obtain ⟨n, hn⟩ := h (A ⧸ I) y hy
  refine ⟨n, (I.tmul_one_eq_zero_iff_mem_map _).mp ?_⟩
  have hpow := congr(e $hn)
  rw [baseChangeTensorSelfEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero, map_pow,
    smul_tmul', smul_eq_mul] at hpow
  exact hpow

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
  apply (Algebra.TensorProduct.baseChangeTensorSelfEquiv (A := A) M).injective
  rw [Algebra.TensorProduct.baseChangeTensorSelfEquiv_smul, LinearEquiv.map_zero]
  apply h
  rw [← Algebra.TensorProduct.baseChangeTensorSelfEquiv_smul, hv, LinearEquiv.map_zero]

end Algebra.TensorProduct

/-- A scalar-kernel description over an algebra restricts to each intermediate subalgebra
through the corresponding map of tensor products. -/
lemma Subalgebra.ker_algebraMap_eq_comap_comap_tensorProductMap_val
    {R₀ A S₀ K : Type*} [CommRing R₀] [CommRing A]
    [CommRing S₀] [CommRing K] [Algebra R₀ A] [Algebra R₀ S₀]
    [Algebra A K] (R₁ : Subalgebra R₀ A)
    (prime : Ideal (A ⊗[R₀] S₀))
    (hK : RingHom.ker (algebraMap A K) =
      prime.comap (algebraMap A (A ⊗[R₀] S₀))) :
    RingHom.ker (algebraMap R₁ K) =
      (prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom).comap
        (algebraMap R₁ (R₁ ⊗[R₀] S₀)) := by
  let ι := (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom
  -- Express the scalar maps as inclusions so tensor-map naturality can rewrite them.
  change RingHom.ker ((algebraMap A K).comp R₁.val.toRingHom) =
    (prime.comap ι).comap Algebra.TensorProduct.includeLeftRingHom
  have h := congrArg (Ideal.comap R₁.val.toRingHom) hK
  -- Use the same explicit inclusion to normalize the contracted kernel equality.
  change (RingHom.ker (algebraMap A K)).comap R₁.val.toRingHom =
    (prime.comap Algebra.TensorProduct.includeLeftRingHom).comap R₁.val.toRingHom at h
  simpa only [RingHom.comap_ker, Ideal.comap_comap, ι, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.map_comp_includeLeftRingHom] using h

section FinitePow

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [AddCommGroup M] [Module A M]
  [Module R M] [IsScalarTower R A M] [AddCommGroup N] [Module B N] [Module S N]
  [IsScalarTower S B N] {φ : A →ₐ[R] B}

namespace IsBaseChange

open LinearMap TensorProduct

/-- If `φ : A → B` exhibits `B` as the base change `S ⊗[R] A`, the identification
`S ⊗[R] Aᶥ ≃ Bᶥ` is compatible with `φ`. -/
theorem finitePow_equiv_one_tmul_smul (hφ : IsBaseChange S φ.toLinearMap) (ι : Type*) [Finite ι]
    (a : A) (x : ι → A) :
    (hφ.finitePow ι).equiv (1 ⊗ₜ (a • x)) = φ a • (hφ.finitePow ι).equiv (1 ⊗ₜ x) := by
  ext
  simp [IsBaseChange.equiv_tmul]

/-- **Base change of a map from a finite free module.** Let `φ : A → B` exhibit `B` as the base
change `S ⊗[R] A`, and `e : S ⊗[R] M ≃ N` identify the `B`-module `N` with the base change of the
`A`-module `M`, compatibly with `φ`. Then every `A`-linear `f : Aᵏ → M` has a `B`-linear base
change `f' : Bᵏ → N`, which over `S` is `S ⊗[R] f` read through `S ⊗[R] Aᵏ ≃ Bᵏ` and `e`. -/
theorem exists_restrictScalars_eq_baseChange (hφ : IsBaseChange S φ.toLinearMap)
    {e : S ⊗[R] M ≃ₗ[S] N} (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x))
    {k : ℕ} (f : (Fin k → A) →ₗ[A] M) :
    ∃ f' : (Fin k → B) →ₗ[B] N, f'.restrictScalars S =
      (e.toLinearMap ∘ₗ (f.restrictScalars R).baseChange S) ∘ₗ
        (hφ.finitePow (Fin k)).equiv.symm.toLinearMap := by
  -- Send the basis vectors of `Bᵏ` to the images under `e` of the values of `f` on those of `Aᵏ`.
  refine ⟨Fintype.linearCombination B fun j ↦ e (1 ⊗ₜ f fun i ↦ if j = i then 1 else 0),
    (LinearEquiv.eq_comp_toLinearMap_symm _ _).mpr (LinearMap.ext fun t ↦ ?_)⟩
  induction t using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [coe_comp, Function.comp_apply, IsBaseChange.equiv_tmul, baseChange_tmul,
      coe_restrictScalars, LinearEquiv.coe_toLinearMap]
    rw [pi_apply_eq_sum_univ f x, map_smul_of_tower, ← mul_one s, ← smul_eq_mul, ← smul_tmul',
      map_smul, tmul_sum, map_sum]
    simp [Fintype.linearCombination_apply, he]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Base change of finitely generated projective modules.** In the setting of
`IsBaseChange.exists_restrictScalars_eq_baseChange`, if `M` is finitely generated and projective
over `A`, then `N` is finitely generated and projective over `B`: the base change of a retraction
`Aʳ → M` with section `s` is a retraction `Bʳ → N`, whose section is the base change of `s`. No
flatness is needed, and `A`, `B` need not be commutative. -/
theorem projective_and_finite_of_equiv [Module.Projective A M] [Module.Finite A M]
    (hφ : IsBaseChange S φ.toLinearMap) {e : S ⊗[R] M ≃ₗ[S] N}
    (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    Module.Projective B N ∧ Module.Finite B N := by
  obtain ⟨r, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let c := (hφ.finitePow (Fin r)).equiv
  obtain ⟨π', hπ'⟩ := hφ.exists_restrictScalars_eq_baseChange he π
  obtain ⟨p', hp'⟩ :=
    hφ.exists_restrictScalars_eq_baseChange (hφ.finitePow_equiv_one_tmul_smul (Fin r)) (s ∘ₗ π)
  -- The base change of `s` is a section of `π'`; it is `B`-linear, as it composes with the
  -- surjection `π'` to the `B`-linear base change `p'` of `s ∘ π`.
  let s'' : N →ₗ[S] (Fin r → B) :=
    c.toLinearMap ∘ₗ (s.restrictScalars R).baseChange S ∘ₗ e.symm.toLinearMap
  have hs'' (y : Fin r → B) : s'' (π' y) = p' y := by
    have h₁ := LinearMap.congr_fun hπ' y
    have h₂ := LinearMap.congr_fun hp' y
    simp only [coe_restrictScalars] at h₁ h₂
    simp [s'', h₁, h₂, c, baseChange_comp]
  have hid : (π.restrictScalars R).baseChange S ∘ₗ (s.restrictScalars R).baseChange S = .id := by
    rw [← baseChange_comp, ← restrictScalars_comp, hπs]
    ext
    simp
  have hπs' (z : N) : π' (s'' z) = z := by
    have h₁ := LinearMap.congr_fun hπ' (s'' z)
    simp only [coe_restrictScalars] at h₁
    rw [h₁]
    simp only [s'', c, coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    simpa using congr_arg e (LinearMap.congr_fun hid (e.symm z))
  have hπ'surj : Function.Surjective π' := Function.RightInverse.surjective hπs'
  let s' : N →ₗ[B] (Fin r → B) :=
    { toFun := s''
      map_add' := map_add s''
      map_smul' := fun b z ↦ by
        obtain ⟨y, rfl⟩ := hπ'surj z
        rw [← map_smul, hs'', hs'', map_smul, RingHom.id_apply] }
  exact ⟨.of_split s' π' (LinearMap.ext hπs'), .of_surjective π' hπ'surj⟩

end IsBaseChange

end FinitePow
