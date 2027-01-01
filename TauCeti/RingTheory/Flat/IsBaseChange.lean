/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
-- `Module.Flat K S` holds over a field `K`, as
-- `IsBaseChange.exists_linearMap_eq_centralizerSingletonAlgEquiv` needs.
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Injectivity of base-change maps along flat ring maps

Let `S` be a flat `R`-algebra. Mathlib's `IsBaseChange.of_left_exact` says that kernels commute
with base change from `R` to `S`: in a commutative diagram with left exact rows

```text
0 → M₁ --f--> M₂ --g--> M₃
    |h₁       |h₂       |h₃
    v         v         v
0 → N₁ --f'-> N₂ --g'-> N₃
```

of `R`-modules `Mᵢ` and `S`-modules `Nᵢ`, if `h₂` and `h₃` are base changes, so is `h₁`. This file
records the weaker hypotheses that suffice, in the form used to compare sections of sheaves over
covers whose overlaps are only partially controlled:

* if `f` is injective and `h₂` is a base change, the induced map `S ⊗[R] M₁ → N₁` is injective;
* if `h₂` is a base change and the induced map `S ⊗[R] M₃ → N₃` is only injective, then `h₁` is
  still a base change.

Flatness of `S` can also be traded for flatness of `M₃`: if the top row is a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` with `M₃` flat, then it stays exact after tensoring with any `S`, so `h₁`
is a base change for every `R`-algebra `S`. This is the form in which the kernel of a surjective
Čech differential onto flat modules commutes with arbitrary base change.

The same holds over a base-changed algebra. If `φ : A → B` exhibits `B` as `S ⊗[R] A` and the
`B`-module `N` is `S ⊗[R] M` compatibly with `φ`, every map `f : Aᵏ → M` has a `B`-linear base
change `f' : Bᵏ → N` (`IsBaseChange.exists_restrictScalars_eq_baseChange`); if `f` is surjective
and `M` is flat over `R`, then `f'` is surjective and its kernel is the base change of `ker f`.
This is how resolutions of `R`-flat modules over `A` are transported to `B`.

For compatible pairs `ker (f.coprod (-g))`, projection to the second factor also has an
injective scalar-extension comparison if the comparisons for `f` and for multiplication on
`ker g` are injective. Dually, that comparison is surjective if the comparison for `f` is
surjective and multiplication on the cokernel of `g` is injective. These are the linear-algebra
steps in formal gluing
([Stacks, Proposition 15.91.16](https://stacks.math.columbia.edu/tag/05ER)).

For a finitely generated `R`-module `M`, the first criterion compares `Hom_R(M, N)` with
`Hom_R(Rⁿ, N)` along a surjection `Rⁿ → M`, and shows that the comparison map
`S ⊗[R] Hom_R(M, N) → Hom_S(S ⊗[R] M, S ⊗[R] N)` is injective. Mathlib's
`Module.FinitePresentation.isBaseChange_map` shows that it is bijective when `M` is finitely
presented; injectivity needs only finite generation
([Stacks, Lemma 10.10.2](https://stacks.math.columbia.edu/tag/087R)). Applied to endomorphisms,
it shows that an algebra acting faithfully on a finitely generated module still acts faithfully
after flat base change.

Mathlib's `Module.Flat.eqLocus_lTensor_eq` says that equalizers commute with flat base change.
In the language of base change maps: if `i : M → M'` and `j : N → N'` are base changes along a flat
`R → S` and the `S`-linear maps `f' g' : M' → N'` restrict along `i` to `j ∘ f` and `j ∘ g`, then
the equalizer of `f'` and `g'` is the `S`-span of the image under `i` of the equalizer of `f` and
`g`. This is the form in which faithfully flat descent produces invariant elements.

## Main results

* `LinearMap.liftBaseChange_injective_of_isBaseChange`: injectivity of `S ⊗[R] M₁ → N₁`.
* `IsBaseChange.exact_iff_of_faithfullyFlat`: faithfully flat base change preserves and
  reflects exactness.
* `AlgHom.rTensor_toLinearMap_injective`: an injective algebra homomorphism `A → B` induces an
  injection `A ⊗[R] V → B ⊗[R] V` if `A ⊗[R] V` is flat over `A`.
* `LinearMap.injective_liftBaseChange_snd_ker_coprod`: injectivity of the comparison from
  compatible pairs to the second factor.
* `LinearMap.surjective_liftBaseChange_snd_ker_coprod`: surjectivity of that comparison.
* `LinearMap.tensorProduct_injective`: for flat `S` and finitely generated `M`, the comparison
  map `S ⊗[R] Hom_R(M, N) → Hom_S(S ⊗[R] M, S ⊗[R] N)` is injective.
* `IsBaseChange.of_left_exact_of_lTensor`: the five-lemma criterion for an arbitrary `R`-algebra
  `S`, assuming that tensoring the top row with `S` keeps it left exact.
* `IsBaseChange.of_left_exact_of_injective`: the variant of `IsBaseChange.of_left_exact` with an
  injective right base-change map.
* `IsBaseChange.of_left_exact_of_surjective`: the variant for an arbitrary `R`-algebra `S`, when
  the top row is short exact with flat right term.
* `IsBaseChange.centralizerMap_singleton`: along a flat ring map, centralizers of elements in an
  algebra commute with base change.
* `IsBaseChange.centralizerSingletonAlgEquiv`: an isomorphism between the centralizers of an element
  of `A` and of an element of `A'` extends to the base changes along a flat ring map.
* `IsBaseChange.exists_linearMap_eq_centralizerSingletonAlgEquiv`: over a field, this extension is
  the restriction of a linear map between the base changes.
* `IsBaseChange.injective_of_flat`: a base change map out of a flat module is injective when
  `algebraMap R S` is injective.
* `IsBaseChange.injective_of_exact_of_flat`: an injection with flat cokernel stays injective after
  base change to an arbitrary `R`-algebra `S`.
* `IsBaseChange.exists_surjective_ker_equiv`: the base change of a surjection `Aᵏ → M` onto an
  `R`-flat module is a surjection `Bᵏ → N` whose kernel is the base change of the original kernel.
* `IsBaseChange.span_image_inf_of_flat`: along a flat ring map, spans of images under a base change
  map commute with intersections.
* `IsBaseChange.eqLocus_eq_span_image_of_flat`: along a flat ring map, the equalizer of two maps
  between base changes is spanned by the image of the equalizer of the maps they extend.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

section LeftExact

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [Module R M₁] [Module R M₂] [Module R M₃]
  [Module R N₁] [Module R N₂] [Module R N₃] [Module S N₁] [Module S N₂] [Module S N₃]
  [IsScalarTower R S N₁] [IsScalarTower R S N₂] [IsScalarTower R S N₃]
  {h₁ : M₁ →ₗ[R] N₁} {h₂ : M₂ →ₗ[R] N₂} {h₃ : M₃ →ₗ[R] N₃}
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[S] N₂} {g' : N₂ →ₗ[S] N₃}

/-- Let `S` be flat over `R` and let `f : M₁ → M₂` be injective. If `h₂ : M₂ → N₂` is a base change
and `h₂ ∘ f = f' ∘ h₁`, then the map `S ⊗[R] M₁ → N₁` induced by `h₁` is injective. -/
theorem LinearMap.liftBaseChange_injective_of_isBaseChange [Module.Flat R S]
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) (isb₂ : IsBaseChange S h₂)
    (inj : Function.Injective f) : Function.Injective (h₁.liftBaseChange S) := by
  refine Function.Injective.of_comp (f := f') ?_
  rw [← LinearMap.coe_comp, ← LinearMap.liftBaseChange_comp_baseChange S comm,
    LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact isb₂.liftBaseChange_injective.comp (Module.Flat.lTensor_preserves_injective_linearMap f inj)

/-- If the vertical maps in a commutative diagram of two rows of linear maps are base
changes along a faithfully flat algebra, the top row is exact if and only if the bottom
row is exact. -/
theorem IsBaseChange.exact_iff_of_faithfullyFlat [Module.FaithfullyFlat R S]
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₁ : IsBaseChange S h₁) (isb₂ : IsBaseChange S h₂) (isb₃ : IsBaseChange S h₃) :
    Function.Exact f g ↔ Function.Exact f' g' := by
  rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact R S,
    ← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor]
  exact LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ f' g' _ _ _
    (LinearMap.liftBaseChange_comp_baseChange S comm₁).symm
    (LinearMap.liftBaseChange_comp_baseChange S comm₂).symm
    isb₁.liftBaseChange_bijective.surjective isb₂.liftBaseChange_bijective
    isb₃.liftBaseChange_bijective.injective

/-- **Kernels commute with base change when tensoring keeps the top row left exact.** Let `S` be
any `R`-algebra, and consider a commutative diagram with rows `M₁ → M₂ → M₃` of `R`-modules and a
left exact row `0 → N₁ → N₂ → N₃` of `S`-modules. If the tensored row
`0 → S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃` is left exact, `h₂ : M₂ → N₂` is a base change and the map
`S ⊗[R] M₃ → N₃` induced by `h₃` is injective, then `h₁ : M₁ → N₁` is a base change. The variants
`IsBaseChange.of_left_exact_of_injective` and `IsBaseChange.of_left_exact_of_surjective` supply
the exactness of the tensored row from flatness of `S` or of `M₃`. -/
theorem IsBaseChange.of_left_exact_of_lTensor
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exactS : Function.Exact (f.lTensor S) (g.lTensor S))
    (injS : Function.Injective (f.lTensor S))
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ := by
  have hb : Function.Bijective (h₁.liftBaseChange S) := by
    refine LinearMap.bijective_of_bijective_of_injective_of_left_exact
      ((f.baseChange S).restrictScalars R) ((g.baseChange S).restrictScalars R)
      (f'.restrictScalars R) (g'.restrictScalars R) ((h₁.liftBaseChange S).restrictScalars R)
      ((h₂.liftBaseChange S).restrictScalars R) ((h₃.liftBaseChange S).restrictScalars R)
      ?_ ?_ exactS exact₂ ?_ inj₃ injS inj₂
    · exact congrArg (LinearMap.restrictScalars R)
        (LinearMap.liftBaseChange_comp_baseChange S comm₁).symm
    · exact congrArg (LinearMap.restrictScalars R)
        (LinearMap.liftBaseChange_comp_baseChange S comm₂).symm
    · exact isb₂.liftBaseChange_bijective
  exact IsBaseChange.iff_liftBaseChange_bijective.2 hb

/-- **Kernels commute with flat base change**, with an injective comparison on the right. Let `S`
be flat over `R`, and consider a commutative diagram with left exact rows
`0 → M₁ → M₂ → M₃` of `R`-modules and `0 → N₁ → N₂ → N₃` of `S`-modules. If `h₂ : M₂ → N₂` is a
base change and the map `S ⊗[R] M₃ → N₃` induced by `h₃` is injective, then `h₁ : M₁ → N₁` is a
base change. Compare `IsBaseChange.of_left_exact`, which assumes that `h₃` is a base change. -/
theorem IsBaseChange.of_left_exact_of_injective [Module.Flat R S]
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exact₁ : Function.Exact f g) (inj₁ : Function.Injective f)
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ :=
  IsBaseChange.of_left_exact_of_lTensor S comm₁ comm₂ isb₂ inj₃
    (Module.Flat.lTensor_exact S exact₁)
    (Module.Flat.lTensor_preserves_injective_linearMap f inj₁) exact₂ inj₂

/-- **Kernels of surjections onto flat modules commute with base change.** Let `S` be any
`R`-algebra, and consider a commutative diagram whose top row `0 → M₁ → M₂ → M₃ → 0` is a short
exact sequence of `R`-modules with `M₃` flat, and whose bottom row `0 → N₁ → N₂ → N₃` is a left
exact sequence of `S`-modules. If `h₂ : M₂ → N₂` is a base change and the map `S ⊗[R] M₃ → N₃`
induced by `h₃` is injective, then `h₁ : M₁ → N₁` is a base change. Compare
`IsBaseChange.of_left_exact_of_injective`, which assumes `S` flat instead. -/
theorem IsBaseChange.of_left_exact_of_surjective [Module.Flat R M₃]
    (comm₁ : h₂.comp f = (f'.restrictScalars R).comp h₁)
    (comm₂ : h₃.comp g = (g'.restrictScalars R).comp h₂)
    (isb₂ : IsBaseChange S h₂) (inj₃ : Function.Injective (h₃.liftBaseChange S))
    (exact₁ : Function.Exact f g) (inj₁ : Function.Injective f) (surj₁ : Function.Surjective g)
    (exact₂ : Function.Exact f' g') (inj₂ : Function.Injective f') : IsBaseChange S h₁ :=
  -- Tensoring with `S` keeps `f` injective because the cokernel `M₃` of `f` is flat.
  IsBaseChange.of_left_exact_of_lTensor S comm₁ comm₂ isb₂ inj₃ (lTensor_exact S exact₁ surj₁)
    (LinearMap.lTensor_injective_of_exact_of_flat g surj₁ f inj₁ exact₁ S) exact₂ inj₂

/-- **An injection with flat cokernel stays injective after base change.** Let `S` be any
`R`-algebra and let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of `R`-modules with `M₃`
flat. If `h₁ : M₁ → N₁` and `h₂ : M₂ → N₂` are base changes and the `S`-linear map
`f' : N₁ → N₂` extends `f : M₁ → M₂`, then `f'` is injective. -/
theorem IsBaseChange.injective_of_exact_of_flat [Module.Flat R M₃]
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) (isb₁ : IsBaseChange S h₁)
    (isb₂ : IsBaseChange S h₂) (exact : Function.Exact f g) (inj : Function.Injective f)
    (surj : Function.Surjective g) : Function.Injective f' := by
  refine (Function.Injective.of_comp_iff' f' isb₁.liftBaseChange_bijective).mp ?_
  rw [← LinearMap.coe_comp, ← LinearMap.liftBaseChange_comp_baseChange S comm,
    LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact isb₂.liftBaseChange_injective.comp
    (LinearMap.lTensor_injective_of_exact_of_flat g surj f inj exact S)

/-- **Centralizers commute with flat base change.** Let `S` be flat over `R` and let the
`R`-algebra homomorphism `f : A → B` exhibit the `S`-algebra `B` as the base change of `A`. Then the
centralizer of `f x` in `B` is the base change of the centralizer of `x` in `A`. -/
theorem IsBaseChange.centralizerMap_singleton {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Module.Flat R S] {f : A →ₐ[R] B}
    (hf : IsBaseChange S f.toLinearMap) (x : A) :
    IsBaseChange S (f.centralizerMap S (Set.image_singleton (a := x)).ge).toLinearMap := by
  -- the centralizer of `z` is the kernel of `y ↦ z * y - y * z`
  have hR : Function.Exact (Subalgebra.centralizer R {x}).val.toLinearMap
      (LinearMap.mulLeft R x - LinearMap.mulRight R x) := fun y ↦ by
    simp [Subalgebra.mem_centralizer_singleton_iff, sub_eq_zero, commute_iff_eq]
  have hS : Function.Exact (Subalgebra.centralizer S {f x}).val.toLinearMap
      (LinearMap.mulLeft S (f x) - LinearMap.mulRight S (f x)) := fun y ↦ by
    simp [Subalgebra.mem_centralizer_singleton_iff, sub_eq_zero, commute_iff_eq]
  exact .of_left_exact S _ _ _ (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)
    hf hf hR Subtype.val_injective hS Subtype.val_injective

section CentralizerEquiv

variable {S} {A B A' B' : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B'] [Algebra S B']
  [IsScalarTower R S B'] [Module.Flat R S] {φ : A →ₐ[R] B} {φ' : A' →ₐ[R] B'}
  (hφ : IsBaseChange S φ.toLinearMap) (hφ' : IsBaseChange S φ'.toLinearMap) {x : A} {x' : A'}
  (e : Subalgebra.centralizer R {x} ≃ₐ[R] Subalgebra.centralizer R {x'})

/-- **Extension of scalars for isomorphisms of centralizers.** Let `S` be flat over `R`, and let the
`S`-algebras `B` and `B'` be the base changes of `A` and `A'` by `φ` and `φ'`. An isomorphism over
`R` from the centralizer of `x ∈ A` to the one of `x' ∈ A'` extends to an isomorphism over `S` from
the centralizer of `φ x` to the one of `φ' x'`. -/
noncomputable def IsBaseChange.centralizerSingletonAlgEquiv :
    Subalgebra.centralizer S {φ x} ≃ₐ[S] Subalgebra.centralizer S {φ' x'} :=
  (hφ.centralizerMap_singleton S x).algEquiv.symm.trans <|
    (Algebra.TensorProduct.congr .refl e).trans (hφ'.centralizerMap_singleton S x').algEquiv

@[simp]
theorem IsBaseChange.centralizerSingletonAlgEquiv_centralizerMap
    (c : Subalgebra.centralizer R {x}) :
    hφ.centralizerSingletonAlgEquiv hφ' e (φ.centralizerMap S Set.image_singleton.ge c) =
      φ'.centralizerMap S Set.image_singleton.ge (e c) := by
  simp [IsBaseChange.centralizerSingletonAlgEquiv]

@[simp]
theorem IsBaseChange.centralizerSingletonAlgEquiv_symm :
    (hφ.centralizerSingletonAlgEquiv hφ' e).symm = hφ'.centralizerSingletonAlgEquiv hφ e.symm :=
  (rfl)

/-- If the isomorphism `e` between the centralizers is the restriction of a linear map `L : A → A'`,
then its extension to the base changes is the restriction of the extension of `L`. -/
theorem IsBaseChange.coe_centralizerSingletonAlgEquiv_apply (L : A →ₗ[R] A')
    (hL : ∀ c : Subalgebra.centralizer R {x}, L c = e c) (c : Subalgebra.centralizer S {φ x}) :
    (hφ.centralizerSingletonAlgEquiv hφ' e c : B') = hφ.lift (φ'.toLinearMap ∘ₗ L) (c : B) := by
  refine LinearMap.congr_fun ((hφ.centralizerMap_singleton S x).algHom_ext
    ((Subalgebra.val _).toLinearMap ∘ₗ (hφ.centralizerSingletonAlgEquiv hφ' e).toLinearMap)
    (hφ.lift (φ'.toLinearMap ∘ₗ L) ∘ₗ (Subalgebra.val _).toLinearMap) fun c ↦ ?_) c
  have h := hφ.lift_eq (φ'.toLinearMap ∘ₗ L) (c : A)
  simp_all

/-- Over a field, the extension to the base changes of an isomorphism between the centralizers of
`x ∈ A` and of `x' ∈ A'` is the restriction of a linear map between the base changes. -/
theorem IsBaseChange.exists_linearMap_eq_centralizerSingletonAlgEquiv {K : Type*} [Field K]
    [Algebra K S] [Algebra K A] [Algebra K B] [IsScalarTower K S B] [Algebra K A'] [Algebra K B']
    [IsScalarTower K S B'] {φ : A →ₐ[K] B} {φ' : A' →ₐ[K] B'} (hφ : IsBaseChange S φ.toLinearMap)
    (hφ' : IsBaseChange S φ'.toLinearMap) {x : A} {x' : A'}
    (e : Subalgebra.centralizer K {x} ≃ₐ[K] Subalgebra.centralizer K {x'}) :
    ∃ L : B →ₗ[S] B', ∀ c, (hφ.centralizerSingletonAlgEquiv hφ' e c : B') = L c := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := (Subalgebra.centralizer K {x}).toSubmodule)
    ((Subalgebra.val _).toLinearMap ∘ₗ e.toLinearMap)
  exact ⟨_, hφ.coe_centralizerSingletonAlgEquiv_apply hφ' e L (LinearMap.congr_fun hL)⟩

end CentralizerEquiv

end LeftExact

/-- A base change map `f : M → N` out of a flat module is injective when `algebraMap R S` is
injective. -/
theorem IsBaseChange.injective_of_flat {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S]
    [FaithfulSMul R S] [AddCommMonoid M] [Module R M] [Module.Flat R M] [AddCommMonoid N]
    [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Injective f :=
  (LinearMap.injective_iff_tensorProduct_mk_injective hf.liftBaseChange_injective).2
    (Module.Flat.tensorProduct_mk_injective R M S)

/-- An injective homomorphism `σ : A → B` of `R`-algebras induces an injection
`A ⊗[R] V → B ⊗[R] V` if `A ⊗[R] V` is flat over `A`. This holds if `V` is flat over `R`, and also
for every `V` if `A` is a field. -/
theorem AlgHom.rTensor_toLinearMap_injective {R A B V : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [CommSemiring B] [Algebra R B] [AddCommMonoid V] [Module R V]
    [Module.Flat A (A ⊗[R] V)] {σ : A →ₐ[R] B} (hσ : Function.Injective σ) :
    Function.Injective (σ.toLinearMap.rTensor V) := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' σ.comp_algebraMap.symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hσ
  have hσ' : IsScalarTower.toAlgHom R A B = σ := AlgHom.ext fun _ ↦ rfl
  convert (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B V).injective.comp
    (Module.Flat.tensorProduct_mk_injective (R := A) (S := B) (M := A ⊗[R] V)) using 1
  funext x
  rw [Function.comp_apply, TensorProduct.mk_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul, hσ']

namespace LinearMap

open Function

variable {S} {M N P : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

/-- Scalar extension of the projection from compatible pairs to the second factor is
injective if the comparison for the first map and multiplication on the kernel of the
second map are injective. No finiteness or faithful flatness is required. -/
theorem injective_liftBaseChange_snd_ker_coprod (f : M →ₗ[R] P) (g : N →ₗ[S] P)
    (hf : Injective (f.liftBaseChange S))
    (hg : Injective (((LinearMap.id : g.ker →ₗ[S] g.ker).restrictScalars R).liftBaseChange S)) :
    Injective (((LinearMap.snd R M N).domRestrict
      (f.coprod (-g.restrictScalars R)).ker).liftBaseChange S) := by
  let K := (f.coprod (-g.restrictScalars R)).ker
  let a : g.ker →ₗ[R] K :=
    ((LinearMap.inr R M N).comp (g.ker.subtype.restrictScalars R)).codRestrict K
      (fun n ↦ by simp [K, LinearMap.mem_ker])
  let b : K →ₗ[R] M := (LinearMap.fst R M N).domRestrict K
  let c : K →ₗ[R] N := (LinearMap.snd R M N).domRestrict K
  have hK (k : K) : f k.val.1 = g k.val.2 := by
    simpa only [K, LinearMap.mem_ker, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.coe_restrictScalars, sub_eq_zero, ← sub_eq_add_neg]
      using k.property
  have ha : Injective a := by
    intro n n' h
    exact Subtype.ext (congrArg (fun k : K ↦ k.val.2) h)
  have hab : Exact a b := by
    intro k
    constructor
    · intro hk
      refine ⟨⟨k.val.2, ?_⟩, ?_⟩
      · have hk0 : k.val.1 = 0 := by simpa [b] using hk
        simpa [hk0] using (hK k).symm
      · apply Subtype.ext
        exact Prod.ext hk.symm rfl
    · rintro ⟨n, rfl⟩
      simp [a, b, LinearMap.codRestrict]
  have hfc : (f.liftBaseChange S).restrictScalars R ∘ₗ b.lTensor S =
      (g.restrictScalars R) ∘ₗ (c.liftBaseChange S).restrictScalars R := by
    ext s k
    simp [b, c, hK k]
  let μ := ((LinearMap.id : g.ker →ₗ[S] g.ker).restrictScalars R).liftBaseChange S
  have hca : (c.liftBaseChange S).restrictScalars R ∘ₗ a.lTensor S =
      (g.ker.subtype.restrictScalars R) ∘ₗ μ.restrictScalars R := by
    ext s n
    simp [a, c, μ, LinearMap.codRestrict]
  -- Apply the four lemma to the exact rows starting in zero, with vertical maps
  -- multiplication, the compatible-pairs comparison, and the comparison for `f`.
  exact LinearMap.injective_of_surjective_of_injective_of_injective
    (0 : Unit →ₗ[R] S ⊗[R] g.ker) (a.lTensor S) (b.lTensor S)
    (0 : Unit →ₗ[R] g.ker) (g.ker.subtype.restrictScalars R) (g.restrictScalars R)
    (0 : Unit →ₗ[R] Unit) (μ.restrictScalars R) ((c.liftBaseChange S).restrictScalars R)
    ((f.liftBaseChange S).restrictScalars R) (by simp) hca.symm hfc.symm
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap a ha))
    (Module.Flat.lTensor_exact S hab)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr g.ker.subtype_injective)
    (fun _ ↦ ⟨(), rfl⟩) hg hf

/-- Scalar extension of the projection from compatible pairs to the second factor is
surjective if the comparison for the first map is surjective and multiplication on the
cokernel of the second map is injective. No finiteness or faithful flatness is required. -/
theorem surjective_liftBaseChange_snd_ker_coprod (f : M →ₗ[R] P) (g : N →ₗ[S] P)
    (hf : Surjective (f.liftBaseChange S))
    (hg : Injective (((LinearMap.id : (P ⧸ g.range) →ₗ[S] (P ⧸ g.range)).restrictScalars
      R).liftBaseChange S)) :
    Surjective (((LinearMap.snd R M N).domRestrict
      (f.coprod (-g.restrictScalars R)).ker).liftBaseChange S) := by
  let K := (f.coprod (-g.restrictScalars R)).ker
  let c : K →ₗ[R] N := (LinearMap.snd R M N).domRestrict K
  have hK (k : K) : f k.val.1 = g k.val.2 := by
    simpa only [K, LinearMap.mem_ker, LinearMap.coprod_apply,
      LinearMap.neg_apply, LinearMap.coe_restrictScalars, sub_eq_zero, ← sub_eq_add_neg]
      using k.property
  -- The first factor modulo the image of `g`, and the elements of `M` it kills.
  let ψ : M →ₗ[R] P ⧸ g.range := (g.range.mkQ.restrictScalars R) ∘ₗ f
  let μ := ((LinearMap.id : (P ⧸ g.range) →ₗ[S] (P ⧸ g.range)).restrictScalars R).liftBaseChange S
  have hμ (t : S ⊗[R] M) : μ (ψ.lTensor S t) = g.range.mkQ (f.liftBaseChange S t) := by
    induction t with
    | tmul s m => simp [μ, ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- Projection to the first factor maps the compatible pairs onto `ker ψ`.
  let b : K →ₗ[R] ψ.ker := ((LinearMap.fst R M N).domRestrict K).codRestrict ψ.ker
    fun k ↦ by simp [ψ, hK k]
  have hb : Surjective b := by
    rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ : f m ∈ g.range := by
      simpa [ψ, Submodule.Quotient.mk_eq_zero] using hm
    refine ⟨⟨(m, n), ?_⟩, rfl⟩
    simp [K, hn]
  have hbk (k : K) : (b k : M) = k.val.1 := rfl
  have hcb (v : S ⊗[R] K) :
      g (c.liftBaseChange S v) =
        f.liftBaseChange S ((ψ.ker.subtype.lTensor S) (b.lTensor S v)) := by
    induction v with
    | tmul s k => simp [c, hbk, hK k]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro n
  -- Lift `g n` to `S ⊗[R] ker ψ` by flatness, then to `S ⊗[R] K`; the error lies in `ker g`.
  obtain ⟨t, ht⟩ := hf (g n)
  have hψt : ψ.lTensor S t = 0 :=
    hg (((hμ t).trans (by simp [ht])).trans (map_zero μ).symm)
  obtain ⟨u, hu⟩ := (Module.Flat.lTensor_exact S ψ.exact_subtype_ker_map t).mp hψt
  obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective S hb u
  have hk : (0, n - c.liftBaseChange S v) ∈ K := by
    simp [K, hcb, hu, ht]
  refine ⟨v + (1 : S) ⊗ₜ[R] ⟨_, hk⟩, ?_⟩
  simpa only [map_add, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.domRestrict_apply,
    LinearMap.snd_apply] using add_sub_cancel (c.liftBaseChange S v) n

end LinearMap

section Hom

variable (R) (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Flat base change of `Hom` out of a finitely generated module.** For a flat `R`-algebra `S`
and a finitely generated `R`-module `M`, the comparison map
`S ⊗[R] Hom_R(M, N) → Hom_S(S ⊗[R] M, S ⊗[R] N)`, `s ⊗ φ ↦ s • φ.baseChange S`, is injective.
When `M` is finitely presented it is bijective (`Module.FinitePresentation.isBaseChange_map`). -/
theorem LinearMap.tensorProduct_injective [Module.Flat R S] [Module.Finite R M] :
    Function.Injective (LinearMap.tensorProduct R S M N) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  -- Precomposition with the surjection `g : Rⁿ → M` embeds `Hom_R(M, N)` into `Hom_R(Rⁿ, N)`,
  -- and the comparison map for the free module `Rⁿ` is bijective.
  have hc : (LinearMap.baseChangeHom R S (Fin n → R) N).comp (g.lcomp R N) =
      (((g.baseChange S).lcomp S (S ⊗[R] N)).restrictScalars R).comp
        (LinearMap.baseChangeHom R S M N) :=
    LinearMap.ext fun φ ↦ LinearMap.baseChange_comp g φ
  have he : LinearMap.tensorProduct R S M N =
      (LinearMap.baseChangeHom R S M N).liftBaseChange S := by
    ext φ m
    simp
  rw [he]
  -- The targets are named: inferring them from the comparison maps is very slow.
  exact LinearMap.liftBaseChange_injective_of_isBaseChange S
    (N₁ := S ⊗[R] M →ₗ[S] S ⊗[R] N) (N₂ := S ⊗[R] (Fin n → R) →ₗ[S] S ⊗[R] N) hc
    (Module.isBaseChange_map_of_finite_free N S (Fin n))
    (LinearMap.lcomp_injective_of_surjective g hg)

end Hom

section Inf

variable {S} {M N : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module S N] [IsScalarTower R S N] {ρ : M →ₗ[R] N}

/-- Along a flat ring map `R → S`, spans of images under a base change map `ρ : M → N` commute with
intersections: `span S (ρ(P₁ ⊓ P₂)) = span S (ρ(P₁)) ⊓ span S (ρ(P₂))`. -/
theorem IsBaseChange.span_image_inf_of_flat (hρ : IsBaseChange S ρ) (P₁ P₂ : Submodule R M) :
    Submodule.span S (ρ '' ↑(P₁ ⊓ P₂)) =
      Submodule.span S (ρ '' P₁) ⊓ Submodule.span S (ρ '' P₂) := by
  rw [hρ.span_image_eq_map_baseChange, hρ.span_image_eq_map_baseChange,
    hρ.span_image_eq_map_baseChange, Submodule.baseChange_inf_of_flat]
  exact Submodule.map_inf _ hρ.equiv.injective

end Inf

section Equalizer

variable {S} {M N M' N' : Type*} [Module.Flat R S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {i : M →ₗ[R] M'} {j : N →ₗ[R] N'}

/-- **Equalizers commute with flat base change.** Let `S` be a flat `R`-algebra, `i : M → M'` and
`j : N → N'` base changes along `R → S`, and `f g : M → N` and `f' g' : M' → N'` linear maps with
`f' ∘ i = j ∘ f` and `g' ∘ i = j ∘ g`. Then the equalizer of `f'` and `g'` is the `S`-span of the
image under `i` of the equalizer of `f` and `g`. This is the form of Mathlib's
`Module.Flat.eqLocus_lTensor_eq` for maps that are only known to be base changes. -/
theorem IsBaseChange.eqLocus_eq_span_image_of_flat (hi : IsBaseChange S i)
    (hj : IsBaseChange S j) {f g : M →ₗ[R] N} {f' g' : M' →ₗ[S] N'}
    (hf : ∀ m, f' (i m) = j (f m)) (hg : ∀ m, g' (i m) = j (g m)) :
    LinearMap.eqLocus f' g' = Submodule.span S (i '' LinearMap.eqLocus f g) := by
  -- Under the identifications `S ⊗[R] M ≃ M'` and `S ⊗[R] N ≃ N'`, `f' - g'` is the base change
  -- of `f - g`.
  have h : hj.equiv.toLinearMap ∘ₗ (f - g).baseChange S = (f' - g') ∘ₗ hi.equiv.toLinearMap := by
    rw [hi.equiv_toLinearMap, hj.equiv_toLinearMap]
    exact LinearMap.liftBaseChange_comp_baseChange S (LinearMap.ext fun m ↦ by simp [hf, hg])
  -- So the kernel of `f' - g'` is the image under `S ⊗[R] M ≃ M'` of that of the base change.
  have hker : (LinearMap.ker ((f - g).baseChange S)).map hi.equiv.toLinearMap =
      LinearMap.ker (f' - g') := by
    rw [← LinearEquiv.ker_comp hj.equiv, h, LinearMap.ker_comp]
    exact Submodule.map_comap_eq_of_surjective hi.equiv.surjective _
  rw [LinearMap.eqLocus_eq_ker_sub, LinearMap.eqLocus_eq_ker_sub, hi.span_image_eq_map_baseChange,
    ← LinearMap.ker_baseChange, hker]

end Equalizer

section FinitePow

variable {S} {A B M N : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower S B N] {φ : A →ₐ[R] B}

namespace IsBaseChange

open LinearMap

/-- **Kernels of free presentations under base change.** In the setting of
`IsBaseChange.exists_restrictScalars_eq_baseChange`, let `f : Aᵏ → M` be surjective and `M` flat
over `R`. Then the base change `f' : Bᵏ → N` of `f` is surjective, and its kernel is the base
change of `ker f`, compatibly with `φ`. This is `IsBaseChange.of_left_exact_of_surjective` for the
short exact sequence `0 → ker f → Aᵏ → M → 0`; no flatness of `S` over `R` is needed. -/
theorem exists_surjective_ker_equiv [Module.Flat R M] (hφ : IsBaseChange S φ.toLinearMap)
    {e : S ⊗[R] M ≃ₗ[S] N} (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x))
    {k : ℕ} {f : (Fin k → A) →ₗ[A] M} (hf : Function.Surjective f) :
    ∃ (f' : (Fin k → B) →ₗ[B] N) (eK : S ⊗[R] ker f ≃ₗ[S] ker f'),
      f'.restrictScalars S = (e.toLinearMap ∘ₗ (f.restrictScalars R).baseChange S) ∘ₗ
        (hφ.finitePow (Fin k)).equiv.symm.toLinearMap ∧ Function.Surjective f' ∧
      ∀ (a : A) (x : ker f), eK (1 ⊗ₜ (a • x)) = φ a • eK (1 ⊗ₜ x) := by
  obtain ⟨f', hf'⟩ := hφ.exists_restrictScalars_eq_baseChange he f
  have hfR : Function.Surjective (f.restrictScalars R) := by rwa [coe_restrictScalars]
  -- On `Aᵏ ⊆ Bᵏ`, `f'` is `f` followed by `M → S ⊗[R] M ≃ N`.
  have hff' (y : Fin k → A) : f' (φ.toLinearMap.compLeft (Fin k) y) = e (1 ⊗ₜ f y) := by
    have hc : (hφ.finitePow (Fin k)).equiv (1 ⊗ₜ y) = φ.toLinearMap.compLeft (Fin k) y := by
      simp [IsBaseChange.equiv_tmul]
    rw [← hc, ← coe_restrictScalars S f', hf']
    simp
  -- The restriction `ker f → ker f'` of `Aᵏ → Bᵏ` is a base change, as `M` is flat over `R`.
  let h₁ : ker f →ₗ[R] ker f' :=
    (φ.toLinearMap.compLeft (Fin k) ∘ₗ (ker f).subtype.restrictScalars R).codRestrict
      ((ker f').restrictScalars R) fun x ↦ by simp [hff', mem_ker.mp x.property]
  have hb : IsBaseChange S h₁ := IsBaseChange.of_left_exact_of_surjective S
    (f := (ker f).subtype.restrictScalars R) (g := f.restrictScalars R)
    (f' := (ker f').subtype.restrictScalars S) (g' := e.symm.toLinearMap ∘ₗ f'.restrictScalars S)
    (h₃ := TensorProduct.mk R S M 1) rfl
    (LinearMap.ext fun y ↦ by simp [hff']) (hφ.finitePow (Fin k))
    (TensorProduct.isBaseChange R M S).liftBaseChange_injective
    (by simpa only [coe_restrictScalars] using exact_subtype_ker_map f) (ker f).injective_subtype
    hfR (by simpa using (exact_subtype_ker_map f').comp_injective _ e.symm.injective (map_zero _))
    (ker f').injective_subtype
  refine ⟨f', hb.equiv, hf', ?_, fun a x ↦ ?_⟩
  · rw [← coe_restrictScalars S f', hf']
    simpa [baseChange_eq_lTensor] using e.surjective.comp
      ((lTensor_surjective S hfR).comp (hφ.finitePow (Fin k)).equiv.symm.surjective)
  · have hh₁ (y : ker f) : (h₁ y : Fin k → B) = φ.toLinearMap.compLeft (Fin k) y := rfl
    ext i
    simp [hb.equiv_tmul, hh₁]

end IsBaseChange

end FinitePow
