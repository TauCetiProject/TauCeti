/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.RelativeSyzygy
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.RingTheory.Extension.SquareZero.BaerSum
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
import TauCeti.Algebra.Homology.Ext.SignComm

/-!
# The degree-two Ext classes of a square-zero extension

Let `E` be a square-zero extension of a flat commutative `A`-algebra `B` by a `B`-module `M`. For a
`B`-module `N`, write `W(N)` and `Z(N)` for the kernels of the action maps `E ⊗[A] N → N` and
`B ⊗[A] N → N`. There are short exact sequences of `B`-modules, functorial in `N`,

`0 → M ⊗[B] N → B ⊗[E] W(N) → Z(N) → 0` and `0 → Z(N) → B ⊗[A] N → N → 0`,

and the product of their connecting classes is a class in `Ext²_B(N, M ⊗[B] N)`. This file
constructs the class and shows that it is natural in `N` and in the extension, that it is additive
for the Baer sum of extensions, and that it vanishes if the extension splits. It therefore defines
an additive map from `Exal_A(B, M)`.

For `M = B` the map takes values in `Ext²_B(N, N)`, and its values are the *degree-two operators* on
`Ext_B(N, N)`: they are linear over `B`, and they commute with all `Ext` classes between
`B`-modules. In particular they are central in the graded ring `Ext_B(N, N)`, and commute with each
other. Operators of this kind, for `B` a complete intersection, were introduced by Gulliksen and
Eisenbud; the support of `Ext_B(N, N)` over the algebra they generate measures how far `N` is from
being perfect.

Flatness of `B` over `A` makes the first sequence exact on the left, so the class needs it.

## Main definitions

* `TauCeti.SquareZeroExtension.syzygyShortComplex`: the first sequence above, as a short complex of
  endofunctors of the category of `B`-modules.
* `TauCeti.SquareZeroExtension.extOneClass`: its connecting class in `Ext¹(Z(N), M ⊗[B] N)`.
* `TauCeti.SquareZeroExtension.extTwoClass`: the class in `Ext²(N, M ⊗[B] N)`.
* `TauCeti.Exal.extTwoClass`: the additive map `Exal_A(B, M) → Ext²(N, M ⊗[B] N)`.
* `TauCeti.Exal.extOperator`: the additive map `Exal_A(B, B) → Ext²(N, N)`.

## Main results

* `TauCeti.SquareZeroExtension.syzygyShortComplex_shortExact`: exactness of the first sequence.
* `TauCeti.SquareZeroExtension.extTwoClass_comp_mk₀`: naturality in the extension.
* `TauCeti.SquareZeroExtension.mk₀_comp_extTwoClass`: naturality in `N`.
* `TauCeti.SquareZeroExtension.comp_extTwoClass`: for `M` flat over `B`, the class commutes with
  `Ext` classes of every degree.
* `TauCeti.Exal.extTwoClass_map_lsmul`, `TauCeti.Exal.extOperator_map_lsmul`: the maps from `Exal`
  are linear over `B`.
* `TauCeti.Exal.mk₀_comp_extTwoClass`, `TauCeti.Exal.mk₀_comp_extOperator`: they are natural in `N`.
* `TauCeti.Exal.comp_extOperator`, `TauCeti.Exal.of_extOperator_mem_center`: the operators commute
  with every `Ext` class, and are central in `Ext_B(N, N)`.

## References

* T. H. Gulliksen, *A change of ring theorem with applications to Poincaré series and intersection
  multiplicity*, Math. Scand. 34 (1974), Theorem 3.1.
* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. 260 (1980), Section 1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section VIII.2.
-/

public section

universe w u v

open CategoryTheory Limits MonoidalCategory Abelian TensorProduct Function

namespace TauCeti

namespace SquareZeroExtension

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {A : Type u} {B M : Type v} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
  [Module B M]

attribute [local instance] algebraRing

/-- The actions of `A` and `E` on a `B`-module form a scalar tower. -/
theorem isScalarTower_ring_moduleCat (E : SquareZeroExtension.{v} A B M) (N : ModuleCat.{v} B) :
    IsScalarTower A E.Ring N :=
  .to₁₂₄ A E.Ring B N

attribute [local instance] isScalarTower_ring_moduleCat

variable (E : SquareZeroExtension.{v} A B M)

/-- The functor sending a `B`-module `N` to `B ⊗[E] W(N)`, for `W(N)` the kernel of
`E ⊗[A] N → N`. -/
@[expose, simps]
noncomputable def baseChangeSyzygyFunctor : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj N := .of B (B ⊗[E.Ring] relativeSyzygy A E.Ring N)
  map f := ModuleCat.ofHom
    ((relativeSyzygyMap A (f.hom.restrictScalars E.Ring)).baseChange B)
  map_id _ := by
    rw [ModuleCat.hom_id, LinearMap.restrictScalars_id, relativeSyzygyMap_id,
      LinearMap.baseChange_id, ModuleCat.ofHom_id]
  map_comp f g := by
    rw [ModuleCat.hom_comp, LinearMap.restrictScalars_comp, relativeSyzygyMap_comp,
      LinearMap.baseChange_comp, ModuleCat.ofHom_comp]

/-- An element of the kernel `M` gives elements of the relative syzygy over `E` of every
`B`-module. -/
theorem ι_tmul_mem_relativeSyzygy (N : ModuleCat.{v} B) (m : M) (n : N) :
    E.ι m ⊗ₜ n ∈ relativeSyzygy A E.Ring N :=
  -- `algebraMap E.Ring B` is `E.π` by definition of `algebraRing`.
  tmul_mem_relativeSyzygy_of_eq_zero (B := B) (E.π_ι m) n

/-- The kernel inclusion `ι : M → E` as an `E`-linear map, for the action of `E` on `M` through
`B`. As a function it is `E.ι` by definition, and `algebraMap E.Ring B` is `E.π` by definition of
`algebraRing`. So `E.exact`, `E.π_surjective` and `E.ι_injective` are the hypotheses on
`E.ιLinearMap` and `algebraMap E.Ring B` in the lemmas on `kerTensorToBaseChangeSyzygy`, and are
used as such below. -/
private def ιLinearMap :
    let := Module.restrictScalars E.Ring B M
    M →ₗ[E.Ring] E.Ring :=
  let := Module.restrictScalars E.Ring B M
  { E.ι with map_smul' x m := (E.mul_ι x m).symm }

/-- The `B`-linear map `M ⊗[B] N → B ⊗[E] W(N)`, `m ⊗ n ↦ 1 ⊗ (ι m ⊗ n)`. -/
noncomputable def tensorToBaseChangeSyzygy (N : ModuleCat.{v} B) :
    M ⊗[B] N →ₗ[B] B ⊗[E.Ring] relativeSyzygy A E.Ring N :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  kerTensorToBaseChangeSyzygy A N E.ιLinearMap E.exact E.π_surjective

@[simp]
theorem tensorToBaseChangeSyzygy_tmul (N : ModuleCat.{v} B) (m : M) (n : N) :
    E.tensorToBaseChangeSyzygy N (m ⊗ₜ n) =
      (1 : B) ⊗ₜ[E.Ring] ⟨E.ι m ⊗ₜ n, E.ι_tmul_mem_relativeSyzygy N m n⟩ :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  kerTensorToBaseChangeSyzygy_tmul ..

/-- The maps `M ⊗[B] N → B ⊗[E] W(N)` are natural in the `B`-module `N`. -/
theorem tensorToBaseChangeSyzygy_lTensor {N N' : ModuleCat.{v} B} (f : N ⟶ N') (t : M ⊗[B] N) :
    E.tensorToBaseChangeSyzygy N' (f.hom.lTensor M t) =
      (relativeSyzygyMap A (f.hom.restrictScalars E.Ring)).baseChange B
        (E.tensorToBaseChangeSyzygy N t) :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  kerTensorToBaseChangeSyzygy_lTensor E.ιLinearMap E.exact E.π_surjective f.hom t

variable {E} in
/-- The maps `M ⊗[B] N → B ⊗[E] W(N)` are natural in the extension `E`: they are compatible with
maps `E → F` over `B`, where `F` is an extension of `B` by `M'` and `E → F` restricts to
`φ : M → M'` on the kernels. -/
theorem relativeSyzygyTransition_tensorToBaseChangeSyzygy {M' : Type v} [AddCommGroup M']
    [Module B M'] {F : SquareZeroExtension.{v} A B M'} [Algebra E.Ring F.Ring]
    [IsScalarTower A E.Ring F.Ring] [IsScalarTower E.Ring F.Ring B]
    (N : ModuleCat.{v} B) [IsScalarTower E.Ring F.Ring N]
    (φ : M →ₗ[B] M') (hφ : ∀ m, algebraMap E.Ring F.Ring (E.ι m) = F.ι (φ m)) (t : M ⊗[B] N) :
    relativeSyzygyTransition A E.Ring F.Ring B N (E.tensorToBaseChangeSyzygy N t) =
      F.tensorToBaseChangeSyzygy N (φ.rTensor N t) :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  let := Module.restrictScalars F.Ring B M'
  have : IsScalarTower F.Ring B M' := .restrictScalars F.Ring B M'
  relativeSyzygyTransition_kerTensorToBaseChangeSyzygy E.ιLinearMap E.exact E.π_surjective
    F.ιLinearMap F.exact F.π_surjective φ hφ t

/-- The sequence `M ⊗[B] N → B ⊗[E] W(N) → Z(N)` is exact. -/
theorem tensorToBaseChangeSyzygy_exact (N : ModuleCat.{v} B) :
    Exact (E.tensorToBaseChangeSyzygy N) (relativeSyzygyBaseChange A E.Ring B N) :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  kerTensorToBaseChangeSyzygy_exact E.ιLinearMap E.exact E.π_surjective

/-- If `B` is flat over `A`, then `M ⊗[B] N → B ⊗[E] W(N)` is injective. -/
theorem tensorToBaseChangeSyzygy_injective [Module.Flat A B] (N : ModuleCat.{v} B) :
    Injective (E.tensorToBaseChangeSyzygy N) :=
  let := Module.restrictScalars E.Ring B M
  have : IsScalarTower E.Ring B M := .restrictScalars E.Ring B M
  kerTensorToBaseChangeSyzygy_injective E.ιLinearMap E.exact E.π_surjective E.ι_injective

/-- The sequence `0 → M ⊗[B] N → B ⊗[E] W(N) → Z(N) → 0`, functorially in the `B`-module `N`. -/
@[expose, simps]
noncomputable def syzygyShortComplex : ShortComplex (ModuleCat.{v} B ⥤ ModuleCat.{v} B) where
  -- A composite in `ModuleCat B` is by definition given by the composite of the linear maps, so the
  -- naturality squares and `zero` are the identities of linear maps proved above.
  X₁ := tensorLeft (ModuleCat.of B M)
  X₂ := E.baseChangeSyzygyFunctor
  X₃ := relativeSyzygyFunctor A B
  f :=
    { app N := ModuleCat.ofHom (E.tensorToBaseChangeSyzygy N)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext <|
        E.tensorToBaseChangeSyzygy_lTensor f }
  g :=
    { app N := ModuleCat.ofHom (relativeSyzygyBaseChange A E.Ring B N)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext <| relativeSyzygyBaseChange_map f.hom }
  zero := NatTrans.ext <| funext fun N ↦ ModuleCat.hom_ext <| LinearMap.ext
    (E.tensorToBaseChangeSyzygy_exact N).apply_apply_eq_zero

/-- If `B` is flat over `A`, the sequence `0 → M ⊗[B] N → B ⊗[E] W(N) → Z(N) → 0` is exact. -/
theorem syzygyShortComplex_shortExact [Module.Flat A B] (N : ModuleCat.{v} B) :
    (E.syzygyShortComplex.map ((evaluation _ _).obj N)).ShortExact :=
  -- The maps of this complex are by definition `E.tensorToBaseChangeSyzygy N` and
  -- `relativeSyzygyBaseChange A E.Ring B N`.
  ModuleCat.shortComplex_shortExact _ (E.tensorToBaseChangeSyzygy_exact N)
    (E.tensorToBaseChangeSyzygy_injective N) (relativeSyzygyBaseChange_surjective E.π_surjective)

variable [Module.Flat A B] [HasExt.{w} (ModuleCat.{v} B)]

/-- The connecting class in `Ext¹(Z(N), M ⊗[B] N)` of the sequence
`0 → M ⊗[B] N → B ⊗[E] W(N) → Z(N) → 0`. -/
noncomputable def extOneClass (N : ModuleCat.{v} B) :
    Ext.{w} ((relativeSyzygyFunctor A B).obj N) (ModuleCat.of B M ⊗ N) 1 :=
  (E.syzygyShortComplex_shortExact N).extClass

/-- The class in `Ext¹(Z(N), M ⊗[B] N)` is the connecting class of `E.syzygyShortComplex` at `N`. -/
theorem extOneClass_def (N : ModuleCat.{v} B) :
    E.extOneClass.{w} N = (E.syzygyShortComplex_shortExact N).extClass :=
  (rfl)

/-- The class in `Ext²(N, M ⊗[B] N)` of a square-zero extension `E` of `B` by `M`: the product of
the connecting classes of `0 → Z(N) → B ⊗[A] N → N → 0` and
`0 → M ⊗[B] N → B ⊗[E] W(N) → Z(N) → 0`. -/
noncomputable def extTwoClass (N : ModuleCat.{v} B) : Ext.{w} N (ModuleCat.of B M ⊗ N) 2 :=
  (relativeSyzygyExtClass A B N).comp (E.extOneClass N) one_add_one_eq_two

/-- The class in `Ext²(N, M ⊗[B] N)` is the product of the two connecting classes. -/
theorem extTwoClass_def (N : ModuleCat.{v} B) :
    E.extTwoClass.{w} N =
      (relativeSyzygyExtClass A B N).comp (E.extOneClass N) one_add_one_eq_two :=
  (rfl)

/-- The class in `Ext¹(Z(N), M ⊗[B] N)` is natural in `N`. -/
theorem mk₀_comp_extOneClass {N N' : ModuleCat.{v} B} (f : N ⟶ N') :
    (Ext.mk₀ ((relativeSyzygyFunctor A B).map f)).comp (E.extOneClass.{w} N') (zero_add 1) =
      (E.extOneClass N).comp (Ext.mk₀ (ModuleCat.of B M ◁ f)) (add_zero 1) := by
  rw [extOneClass_def, extOneClass_def]
  -- `X₁` and `X₃` of `E.syzygyShortComplex` are by definition `tensorLeft (ModuleCat.of B M)` and
  -- `relativeSyzygyFunctor A B`.
  exact Ext.mk₀_map_comp_extClass _ E.syzygyShortComplex_shortExact f

/-- The class in `Ext²(N, M ⊗[B] N)` is natural in `N`. -/
theorem mk₀_comp_extTwoClass {N N' : ModuleCat.{v} B} (f : N ⟶ N') :
    (Ext.mk₀ f).comp (E.extTwoClass.{w} N') (zero_add 2) =
      (E.extTwoClass N).comp (Ext.mk₀ (ModuleCat.of B M ◁ f)) (add_zero 2) := by
  rw [extTwoClass_def, extTwoClass_def, Ext.comp_assoc_of_third_deg_zero, ← mk₀_comp_extOneClass,
    ← Ext.comp_assoc_of_second_deg_zero, ← mk₀_comp_relativeSyzygyExtClass]
  exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

variable {M' : Type v} [AddCommGroup M'] [Module B M'] {F : SquareZeroExtension.{v} A B M'}

variable {E} in
/-- The class in `Ext¹(Z(N), M ⊗[B] N)` is natural in the extension: it is compatible with maps
`f : E → F` over `B`, where `F` is an extension of `B` by `M'` and `f` restricts to `φ : M → M'` on
the kernels. -/
theorem extOneClass_comp_mk₀ (f : E.Ring →ₐ[A] F.Ring) (hπ : ∀ x, F.π (f x) = E.π x)
    (φ : M →ₗ[B] M') (hι : ∀ m, f (E.ι m) = F.ι (φ m)) (N : ModuleCat.{v} B) :
    (E.extOneClass N).comp (Ext.mk₀ (ModuleCat.ofHom φ ▷ N)) (add_zero 1) =
      F.extOneClass.{w} N := by
  let := f.toAlgebra
  -- `algebraMap E.Ring F.Ring` is `f` by definition, so `hπ` and `hι` are statements about it.
  have : IsScalarTower E.Ring F.Ring B := .of_algebraMap_eq fun x ↦ (hπ x).symm
  have : IsScalarTower E.Ring F.Ring N := .to₁₂₄ E.Ring F.Ring B N
  let τ : E.syzygyShortComplex.map ((evaluation _ _).obj N) ⟶
      F.syzygyShortComplex.map ((evaluation _ _).obj N) :=
    { τ₁ := ModuleCat.ofHom φ ▷ N
      τ₂ := ModuleCat.ofHom (relativeSyzygyTransition A E.Ring F.Ring B N)
      τ₃ := 𝟙 _
      -- As in `syzygyShortComplex`, these are identities of linear maps by definition.
      comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun t ↦
        (relativeSyzygyTransition_tensorToBaseChangeSyzygy N φ hι t).symm
      comm₂₃ := ModuleCat.hom_ext <| LinearMap.ext <| relativeSyzygyBaseChange_transition }
  rw [extOneClass_def, extOneClass_def]
  -- By definition `τ.τ₁` is `ModuleCat.ofHom φ ▷ N` and `τ.τ₃` is the identity of `Z(N)`, which is
  -- the last term of both complexes.
  exact ((E.syzygyShortComplex_shortExact N).extClass_naturality
    (F.syzygyShortComplex_shortExact N) τ).trans (Ext.mk₀_id_comp _)

variable {E} in
/-- The class in `Ext²(N, M ⊗[B] N)` is natural in the extension: it is compatible with maps
`f : E → F` over `B`, where `F` is an extension of `B` by `M'` and `f` restricts to `φ : M → M'` on
the kernels. -/
theorem extTwoClass_comp_mk₀ (f : E.Ring →ₐ[A] F.Ring) (hπ : ∀ x, F.π (f x) = E.π x)
    (φ : M →ₗ[B] M') (hι : ∀ m, f (E.ι m) = F.ι (φ m)) (N : ModuleCat.{v} B) :
    (E.extTwoClass N).comp (Ext.mk₀ (ModuleCat.ofHom φ ▷ N)) (add_zero 2) =
      F.extTwoClass.{w} N := by
  rw [extTwoClass_def, Ext.comp_assoc_of_third_deg_zero, extOneClass_comp_mk₀ f hπ φ hι,
    extTwoClass_def]

/-- Isomorphic extensions have the same class. -/
theorem extTwoClass_congr {E F : SquareZeroExtension.{v} A B M} (f : E ⟶ F) (N : ModuleCat.{v} B) :
    E.extTwoClass.{w} N = F.extTwoClass N := by
  simpa using extTwoClass_comp_mk₀ f.toAlgHom f.π_toAlgHom LinearMap.id f.toAlgHom_ι N

/-- The class of the Baer sum of two extensions is the sum of their classes. -/
theorem extTwoClass_baerSum (E F : SquareZeroExtension.{v} A B M) (N : ModuleCat.{v} B) :
    (baerSum E F).extTwoClass.{w} N = E.extTwoClass N + F.extTwoClass N := by
  -- All three classes are images of the class of the fibre product, an extension by `M × M`.
  rw [← extTwoClass_comp_mk₀ (E := E.prod F) (AlgHom.pullbackFst E.π F.π) (by simp)
      (LinearMap.fst B M M) (by simp) N,
    ← extTwoClass_comp_mk₀ (E := E.prod F) (AlgHom.pullbackSnd E.π F.π) (π_prod_pullbackSnd E F)
      (LinearMap.snd B M M) (by simp) N,
    ← extTwoClass_comp_mk₀ (E := E.prod F) (baerSumMk E F) π_baerSumMk
      (LinearMap.fst B M M + LinearMap.snd B M M) (fun p ↦ baerSumMk_ι_ι E F p.fst p.snd) N,
    ← Ext.comp_add, ← Ext.mk₀_add, ← MonoidalPreadditive.add_whiskerRight, ← ModuleCat.ofHom_add]

/-- The class of a split extension is zero. -/
theorem extTwoClass_eq_zero_of_splitting {E : SquareZeroExtension.{v} A B M} (s : E.Splitting)
    (N : ModuleCat.{v} B) : E.extTwoClass.{w} N = 0 := by
  -- The splitting is a map to `E` from the extension of `B` by zero.
  rw [← extTwoClass_comp_mk₀ (E := squareZero A B PUnit.{v + 1})
    (s.toAlgHom.comp (squareZero A B PUnit).π) (by simp) 0
    (fun m ↦ by rw [AlgHom.comp_apply, π_ι, map_zero, LinearMap.zero_apply, map_zero]) N,
    ModuleCat.ofHom_zero, MonoidalPreadditive.zero_whiskerRight, Ext.mk₀_zero, Ext.comp_zero]

/-- If `M` is flat over `B`, the class in `Ext²(N, M ⊗[B] N)` commutes with `Ext` classes `y` of
every degree between `B`-modules, where `M ⊗[B] -` is applied to `y` on the right. -/
theorem comp_extTwoClass [Module.Flat B M] {N N' : ModuleCat.{v} B} (y : TotalExt.{w} N N') :
    TotalExt.comp y (DirectSum.of _ 2 (E.extTwoClass N')) =
      TotalExt.comp (DirectSum.of _ 2 (E.extTwoClass N))
        (TotalExt.map (tensorLeft (ModuleCat.of B M)) y) := by
  have h := TotalExt.comp_degreeTwo_comm (relativeSyzygyShortComplex_shortExact A B)
    E.syzygyShortComplex_shortExact (𝟙 _) y
  rw [TotalExt.map_id] at h
  have hξ (Z : ModuleCat.{v} B) : E.extTwoClass Z =
      (relativeSyzygyExtClass A B Z).comp
        ((E.extOneClass Z).comp (Ext.mk₀ (𝟙 _)) (add_zero 1)) one_add_one_eq_two := by
    rw [Ext.comp_mk₀_id, extTwoClass_def]
  simp only [NatTrans.id_app] at h
  rw [hξ, hξ, relativeSyzygyExtClass_def, relativeSyzygyExtClass_def, extOneClass_def,
    extOneClass_def]
  -- The objects in `h` are values of the functors `𝟭 _` and `tensorLeft (ModuleCat.of B M)`, which
  -- are by definition those in the goal.
  exact h

end SquareZeroExtension

namespace Exal

open SquareZeroExtension

variable {A : Type u} {B M M' : Type v} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  [HasExt.{w} (ModuleCat.{v} B)]

section Module

variable [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M] [AddCommGroup M'] [Module B M']

/-- The additive map `Exal_A(B, M) → Ext²(N, M ⊗[B] N)` sending the class of a square-zero extension
`E` to `E.extTwoClass N`. -/
noncomputable def extTwoClass (N : ModuleCat.{v} B) :
    Exal A B M →+ Ext.{w} N (ModuleCat.of B M ⊗ N) 2 :=
  AddMonoidHom.mk' (Exal.lift (fun E ↦ E.extTwoClass N) fun _ _ ⟨f⟩ ↦ extTwoClass_congr f N) <| by
    intro x y
    induction x using Exal.ind with | h E => ?_
    induction y using Exal.ind with | h F => ?_
    rw [← extensionClass_baerSum, lift_extensionClass, lift_extensionClass, lift_extensionClass,
      extTwoClass_baerSum]

@[simp]
theorem extTwoClass_extensionClass (N : ModuleCat.{v} B) (E : SquareZeroExtension.{v} A B M) :
    extTwoClass.{w} N E.extensionClass = E.extTwoClass N :=
  lift_extensionClass _ _ E

/-- The map `Exal_A(B, M) → Ext²(N, M ⊗[B] N)` is natural in the `B`-module `M`. -/
theorem extTwoClass_map [Module Bᵐᵒᵖ M'] [IsCentralScalar B M'] [Module A M']
    [IsScalarTower A B M'] [IsScalarTower A Bᵐᵒᵖ M'] (φ : M →ₗ[B] M') (N : ModuleCat.{v} B)
    (x : Exal A B M) :
    extTwoClass.{w} N (Exal.map φ x) =
      (extTwoClass N x).comp (Ext.mk₀ (ModuleCat.ofHom φ ▷ N)) (add_zero 2) := by
  induction x using Exal.ind with | h E => ?_
  rw [map_extensionClass, extTwoClass_extensionClass, extTwoClass_extensionClass]
  exact (extTwoClass_comp_mk₀ (E.toPushout φ) (E.π_toPushout φ) φ (E.toPushout_ι φ) N).symm

/-- The map `Exal_A(B, M) → Ext²(N, M ⊗[B] N)` is natural in the `B`-module `N`. -/
theorem mk₀_comp_extTwoClass {N N' : ModuleCat.{v} B} (f : N ⟶ N') (x : Exal A B M) :
    (Ext.mk₀ f).comp (extTwoClass.{w} N' x) (zero_add 2) =
      (extTwoClass N x).comp (Ext.mk₀ (ModuleCat.of B M ◁ f)) (add_zero 2) := by
  induction x using Exal.ind with | h E => ?_
  rw [extTwoClass_extensionClass, extTwoClass_extensionClass, E.mk₀_comp_extTwoClass]

/-- The map `Exal_A(B, M) → Ext²(N, M ⊗[B] N)` is linear over `B`, where `b : B` acts on
`Exal_A(B, M)` by pushout along multiplication by `b`. -/
theorem extTwoClass_map_lsmul (N : ModuleCat.{v} B) (b : B) (x : Exal A B M) :
    extTwoClass.{w} N (Exal.map (LinearMap.lsmul B M b) x) = b • extTwoClass N x := by
  have h : ModuleCat.ofHom (LinearMap.lsmul B M b) = b • 𝟙 (ModuleCat.of B M) :=
    ModuleCat.lsmul_eq_smul_id (.of B M) b
  rw [extTwoClass_map, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Ext.mk₀_smul,
    Ext.comp_smul, Ext.comp_mk₀_id]

/-- If `M` is flat over `B`, the classes in `Ext²(N, M ⊗[B] N)` commute with `Ext` classes of every
degree between `B`-modules. -/
theorem comp_extTwoClass [Module.Flat B M] {N N' : ModuleCat.{v} B} (y : TotalExt.{w} N N')
    (x : Exal A B M) :
    TotalExt.comp y (DirectSum.of _ 2 (extTwoClass N' x)) =
      TotalExt.comp (DirectSum.of _ 2 (extTwoClass N x))
        (TotalExt.map (tensorLeft (ModuleCat.of B M)) y) := by
  induction x using Exal.ind with | h E => ?_
  rw [extTwoClass_extensionClass, extTwoClass_extensionClass, E.comp_extTwoClass]

end Module

/-- The degree-two operators: the additive map `Exal_A(B, B) → Ext²(N, N)` given by the classes in
`Ext²(N, B ⊗[B] N)` of square-zero extensions of `B` by `B`. -/
noncomputable def extOperator (N : ModuleCat.{v} B) : Exal A B B →+ Ext.{w} N N 2 :=
  (Ext.postcomp (Ext.mk₀ (λ_ N).hom) N (add_zero 2)).comp (extTwoClass N)

/-- The operator is the class in `Ext²(N, B ⊗[B] N)` followed by `B ⊗[B] N ≅ N`. -/
theorem extOperator_apply (N : ModuleCat.{v} B) (x : Exal A B B) :
    extOperator.{w} N x = (extTwoClass N x).comp (Ext.mk₀ (λ_ N).hom) (add_zero 2) :=
  (rfl)

/-- The degree-two operators are linear over `B`, where `b : B` acts on `Exal_A(B, B)` by pushout
along multiplication by `b`. -/
theorem extOperator_map_lsmul (N : ModuleCat.{v} B) (b : B) (x : Exal A B B) :
    extOperator.{w} N (Exal.map (LinearMap.lsmul B B b) x) = b • extOperator N x := by
  rw [extOperator_apply, extTwoClass_map_lsmul, Ext.smul_comp, extOperator_apply]

/-- The degree-two operators are natural in the `B`-module `N`. -/
theorem mk₀_comp_extOperator {N N' : ModuleCat.{v} B} (f : N ⟶ N') (x : Exal A B B) :
    (Ext.mk₀ f).comp (extOperator.{w} N' x) (zero_add 2) =
      (extOperator N x).comp (Ext.mk₀ f) (add_zero 2) := by
  -- The unit object `𝟙_ (ModuleCat B)` is `ModuleCat.of B B` by definition.
  have h : ModuleCat.of B B ◁ f ≫ (λ_ N').hom = (λ_ N).hom ≫ f := leftUnitor_naturality f
  rw [extOperator_apply, extOperator_apply, ← Ext.comp_assoc_of_third_deg_zero,
    mk₀_comp_extTwoClass, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, h]

/-- The degree-two operators commute with `Ext` classes of every degree between `B`-modules. -/
theorem comp_extOperator {N N' : ModuleCat.{v} B} (y : TotalExt.{w} N N') (x : Exal A B B) :
    TotalExt.comp y (DirectSum.of _ 2 (extOperator N' x)) =
      TotalExt.comp (DirectSum.of _ 2 (extOperator N x)) y := by
  have h (Z : ModuleCat.{v} B) : DirectSum.of (Ext.{w} Z Z) 2 (extOperator Z x) =
      TotalExt.comp (DirectSum.of _ 2 (extTwoClass Z x)) (TotalExt.mk₀ (λ_ Z).hom) := by
    rw [extOperator_apply, TotalExt.mk₀, TotalExt.comp_of_of _ _ (add_zero 2)]
  rw [h, h, ← TotalExt.comp_assoc, comp_extTwoClass, TotalExt.comp_assoc, TotalExt.comp_assoc]
  have h' := TotalExt.comp_map_mk₀ (tensorLeft (𝟙_ _))
    (leftUnitorNatIso (ModuleCat.{v} B)).hom y
  rw [TotalExt.map_id, leftUnitorNatIso_hom_app, leftUnitorNatIso_hom_app] at h'
  -- The unit object `𝟙_ (ModuleCat B)` in `h'` is `ModuleCat.of B B` by definition.
  exact congrArg _ h'

/-- The degree-two operators are central in the graded ring `Ext(N, N)`. -/
theorem of_extOperator_mem_center (N : ModuleCat.{v} B) (x : Exal A B B) :
    (DirectSum.of _ 2 (extOperator N x) : TotalExt.{w} N N) ∈ Subring.center (TotalExt N N) :=
  Subring.mem_center_iff.2 fun y ↦ by
    rw [TotalExt.mul_eq_comp, TotalExt.mul_eq_comp, comp_extOperator]

end Exal

end TauCeti
