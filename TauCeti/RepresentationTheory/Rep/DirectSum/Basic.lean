/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Intertwining.DirectSum

/-!
# Direct sums of representations

An intertwining map into a finite direct sum is determined by its components
(`Representation.IntertwiningMap.directSumLinearEquiv`, for carriers in arbitrary universes), and
so is a morphism of `Rep` (`Rep.homDirectSumLinearEquiv`). The resulting linear equivalences let
dimension computations use a concrete direct-sum representation without replacing it by a
categorical biproduct. For an arbitrary index type, if all summands but one receive no nonzero
intertwining map from `τ`, then the maps from `τ` into the direct sum are those into the remaining
summand (`Representation.IntertwiningMap.directSumComponentLinearEquiv`).

The natural identification with a dependent product conjugates the direct-sum action to the
componentwise action, so finite direct sums can also be studied through product linear maps.
For arbitrary index types, `Representation.directSumEquivCongr` lifts a family of equivalences to
an equivalence of direct sums, `Representation.directSumCompEquiv` identifies the restriction of a
direct sum with the direct sum of the restrictions, and with decidable equality
`Representation.tprodDirectSumLeftEquiv` lifts `TensorProduct.directSumLeft` to an equivalence of
representations distributing `Representation.tprod` over `Representation.directSum` on the left.
A family of functors into `Rep k G` has a direct sum, `Rep.directSumFunctor`, and a family of
natural isomorphisms induces one of the direct sums, `Rep.directSumFunctorCongr`.
-/

public section

open CategoryTheory Representation DirectSum
open scoped TensorProduct

namespace Representation

/-- The finite direct-sum action becomes the componentwise action under the natural
identification with the dependent product. -/
theorem conj_directSum_linearEquivFunOnFintype
    {k G ι : Type*} [CommSemiring k] [Monoid G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (g : G) :
    (DirectSum.linearEquivFunOnFintype k ι V).conj (directSum ρ g) =
      LinearMap.piMap (fun i ↦ ρ i g) := by
  classical
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearEquiv.conj_apply_apply, LinearMap.coe_piMap, Pi.map_apply,
    DirectSum.linearEquivFunOnFintype_apply, directSum_apply, DirectSum.lmap_apply]
  rw [← DirectSum.linearEquivFunOnFintype_apply k ι V, LinearEquiv.apply_symm_apply]

section Congr

variable {k G ι : Type*} [Semiring k] [Monoid G]
  {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}

/-- **Congruence for a direct sum of representations**: a family `e i : (ρ i).Equiv (σ i)`
induces `(directSum ρ).Equiv (directSum σ)` lifting `DirectSum.congrLinearEquiv`. -/
noncomputable def directSumEquivCongr (e : ∀ i, (ρ i).Equiv (σ i)) :
    (directSum ρ).Equiv (directSum σ) :=
  .mk (DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv) fun g ↦
    LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ by
      simpa [directSum_apply, DirectSum.coe_congrLinearEquiv] using
        LinearMap.ext_iff.mp ((e i).toIntertwiningMap.isIntertwining' g) (x i)

/-- The linear equivalence underlying `directSumEquivCongr` is `DirectSum.congrLinearEquiv`. -/
@[simp] theorem directSumEquivCongr_toLinearEquiv (e : ∀ i, (ρ i).Equiv (σ i)) :
    (directSumEquivCongr e).toLinearEquiv =
      DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv := (rfl)

/-- Evaluating `directSumEquivCongr` on a direct sum applies each equivalence componentwise. -/
@[simp] theorem directSumEquivCongr_apply (e : ∀ i, (ρ i).Equiv (σ i)) (x : ⨁ i, V i)
    (i : ι) : directSumEquivCongr e x i = e i (x i) := by
  simp [directSumEquivCongr, DirectSum.coe_congrLinearEquiv]

/-- The inverse of `directSumEquivCongr` applies the inverse equivalences componentwise. -/
@[simp] theorem directSumEquivCongr_symm_apply (e : ∀ i, (ρ i).Equiv (σ i)) (y : ⨁ i, W i)
    (i : ι) : (directSumEquivCongr e).symm y i = (e i).symm (y i) := by
  rw [← (e i).symm_apply_apply ((directSumEquivCongr e).symm y i),
    ← directSumEquivCongr_apply, Representation.Equiv.apply_symm_apply]

/-- `directSumEquivCongr` maps `v` in summand `i` to `e i v` in summand `i`. -/
@[simp] theorem directSumEquivCongr_lof [DecidableEq ι] (e : ∀ i, (ρ i).Equiv (σ i)) (i : ι)
    (v : V i) : directSumEquivCongr e (lof k ι V i v) = lof k ι W i (e i v) := by
  simp [directSumEquivCongr, DirectSum.coe_congrLinearEquiv]

/-- **Restricting a direct sum** along `f : H →* G` gives the direct sum of the restrictions; the
equivalence is the identity of `⨁ i, V i`. -/
noncomputable def directSumCompEquiv {H : Type*} [Monoid H] (f : H →* G) :
    Representation.Equiv ((directSum ρ).comp f) (directSum fun i ↦ (ρ i).comp f) :=
  .mk (LinearEquiv.refl k _) fun _ ↦ rfl

@[simp] theorem directSumCompEquiv_apply {H : Type*} [Monoid H] (f : H →* G) (x : ⨁ i, V i) :
    directSumCompEquiv (ρ := ρ) f x = x :=
  (rfl)

@[simp] theorem directSumCompEquiv_symm_apply {H : Type*} [Monoid H] (f : H →* G)
    (x : ⨁ i, V i) : (directSumCompEquiv (ρ := ρ) f).symm x = x :=
  (rfl)

end Congr

section TensorProduct

variable {k G ι : Type*} [CommSemiring k] [Monoid G] [DecidableEq ι]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
  {U : Type*} [AddCommMonoid U] [Module k U]
  (τ : ∀ i, Representation k G (W i)) (σ : Representation k G U)

/-- **Tensor products of representations distribute over a direct sum on the left**, lifting
`TensorProduct.directSumLeft` to an equivalence of representations. -/
noncomputable def tprodDirectSumLeftEquiv :
    ((directSum τ).tprod σ).Equiv (directSum fun i ↦ (τ i).tprod σ) :=
  .mk (TensorProduct.directSumLeft k k W U) fun g ↦
    TensorProduct.ext' fun x y ↦ DFinsupp.ext fun i ↦ by simp [directSum_apply]

/-- The linear equivalence underlying `tprodDirectSumLeftEquiv` is `TensorProduct.directSumLeft`. -/
@[simp]
theorem tprodDirectSumLeftEquiv_toLinearEquiv :
    (tprodDirectSumLeftEquiv τ σ).toLinearEquiv = TensorProduct.directSumLeft k k W U :=
  (rfl)

/-- Evaluating `tprodDirectSumLeftEquiv` on a pure tensor projects the left factor onto summand
`i`. -/
@[simp]
theorem tprodDirectSumLeftEquiv_tmul (x : ⨁ i, W i) (y : U) (i : ι) :
    tprodDirectSumLeftEquiv τ σ (x ⊗ₜ[k] y) i = x i ⊗ₜ[k] y :=
  TensorProduct.directSumLeft_tmul k k x y i

/-- The inverse of `tprodDirectSumLeftEquiv` sends `x ⊗ₜ y` in summand `i` to `lof i x ⊗ₜ y`. -/
@[simp]
theorem tprodDirectSumLeftEquiv_symm_lof_tmul (i : ι) (x : W i) (y : U) :
    (tprodDirectSumLeftEquiv τ σ).symm (DirectSum.lof k ι (fun j ↦ W j ⊗[k] U) i (x ⊗ₜ[k] y)) =
      DirectSum.lof k ι W i x ⊗ₜ[k] y :=
  TensorProduct.directSumLeft_symm_lof_tmul k k i x y

end TensorProduct

end Representation

namespace Representation.IntertwiningMap

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [Finite ι] [AddCommMonoid V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
  (τ : Representation k G V) (σ : ∀ i, Representation k G (W i))

/-- Intertwining maps into a finite direct sum are families of intertwining maps into its
summands. The carriers may lie in different universes. -/
noncomputable def directSumLinearEquiv :
    IntertwiningMap τ (directSum σ) ≃ₗ[k] ∀ i, IntertwiningMap τ (σ i) := by
  classical
  let := Fintype.ofFinite ι
  let e := DirectSum.linearEquivFunOnFintype k ι W
  have he (g : G) (x : ⨁ i, W i) (i : ι) : e (directSum σ g x) i = σ i g (e x i) := by
    simp [e, directSum_apply]
  exact
    { toFun f i := ⟨LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ f.toLinearMap, fun g ↦
        LinearMap.ext fun x ↦ by
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
            coe_toLinearMap]
          rw [f.isIntertwining, he]⟩
      invFun f := ⟨e.symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ (f i).toLinearMap, fun g ↦
        LinearMap.ext fun x ↦ e.injective <| funext fun i ↦ by
          simp only [LinearMap.comp_apply]
          rw [he]
          simp [isIntertwining]⟩
      left_inv f := ext <| LinearMap.ext fun x ↦ e.injective <| funext fun i ↦ by simp
      right_inv f := funext fun i ↦ ext <| LinearMap.ext fun x ↦ by simp
      map_add' f f' := funext fun i ↦ ext <| LinearMap.ext fun x ↦ by simp
      map_smul' c f := funext fun i ↦ ext <| LinearMap.ext fun x ↦ by simp }

/-- A component intertwining map evaluates to the corresponding coordinate in the direct sum. -/
@[simp]
theorem directSumLinearEquiv_apply (f : IntertwiningMap τ (directSum σ)) (i : ι) (x : V) :
    directSumLinearEquiv τ σ f i x = f x i := by
  classical
  let := Fintype.ofFinite ι
  simp [directSumLinearEquiv]

/-- The inverse assembles the supplied component intertwining maps. -/
@[simp]
theorem directSumLinearEquiv_symm_apply (f : ∀ i, IntertwiningMap τ (σ i)) (x : V) (i : ι) :
    (directSumLinearEquiv τ σ).symm f x i = f i x := by
  rw [← directSumLinearEquiv_apply τ σ, LinearEquiv.apply_symm_apply]

/-- Taking a component commutes with precomposition. -/
@[simp]
theorem directSumLinearEquiv_comp {V' : Type*} [AddCommMonoid V'] [Module k V']
    {τ' : Representation k G V'} (f : IntertwiningMap τ (directSum σ)) (g : IntertwiningMap τ' τ)
    (i : ι) : directSumLinearEquiv τ' σ (f.comp g) i = (directSumLinearEquiv τ σ f i).comp g := by
  ext x
  simp

end Representation.IntertwiningMap

namespace Representation.IntertwiningMap

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
  {τ : Representation k G V} {σ : ∀ i, Representation k G (W i)}

/-- **Intertwining maps into a direct sum with a single contributing summand.** If every
intertwining map from `τ` to `σ i` is zero for `i ≠ i₀`, then the intertwining maps from `τ` to the
direct sum of the `σ i` are those to `σ i₀`, by projection onto that summand. The index type may be
infinite, and `τ` need not be finitely generated. -/
noncomputable def directSumComponentLinearEquiv (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) :
    IntertwiningMap τ (directSum σ) ≃ₗ[k] IntertwiningMap τ (σ i₀) := by
  classical
  exact
    { toFun f := (component σ i₀).comp f
      map_add' f g := (llcomp τ _ _ (component σ i₀)).map_add f g
      map_smul' c f := (llcomp τ _ _ (component σ i₀)).map_smul c f
      invFun f := (lof σ i₀).comp f
      left_inv f := by
        -- The coordinates of `f` other than `i₀` vanish, so `f` lands in the summand `i₀`.
        refine ext <| LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          simp [DirectSum.lof_apply, ← DirectSum.apply_eq_component]
        · simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hi] using
            congr($(h i hi ((component σ i).comp f)) x).symm
      right_inv f := by
        ext x
        simp }

/-- `directSumComponentLinearEquiv` is composition with the projection onto the summand. -/
@[simp]
theorem directSumComponentLinearEquiv_apply (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) (f : IntertwiningMap τ (directSum σ)) :
    directSumComponentLinearEquiv i₀ h f = (component σ i₀).comp f :=
  (rfl)

/-- The inverse of `directSumComponentLinearEquiv` is composition with the inclusion of the
summand. -/
@[simp]
theorem directSumComponentLinearEquiv_symm_apply [DecidableEq ι] (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) (f : IntertwiningMap τ (σ i₀)) :
    (directSumComponentLinearEquiv i₀ h).symm f = (lof σ i₀).comp f := by
  rw [LinearEquiv.symm_apply_eq]
  ext x
  simp

/-- If every intertwining map from `τ` to `σ i` is zero for `i ≠ i₀`, then the intertwining maps
from `τ` to the direct sum of the `σ i` have the same dimension as those to `σ i₀`. -/
theorem finrank_directSum_eq_of_forall_ne (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) :
    Module.finrank k (IntertwiningMap τ (directSum σ)) =
      Module.finrank k (IntertwiningMap τ (σ i₀)) :=
  (directSumComponentLinearEquiv i₀ h).finrank_eq

end Representation.IntertwiningMap

namespace Rep

universe v w

variable {k G : Type*} [CommSemiring k] [Monoid G] {ι : Type v} [Finite ι]
  (A : Rep.{max v w} k G) (B : ι → Rep.{max v w} k G)

/-- Morphisms into a finite direct sum are families of morphisms into its summands.
The index type may live in a smaller universe than the carriers of the representations. -/
noncomputable def homDirectSumLinearEquiv :
    (A ⟶ Rep.of (directSum fun i ↦ (B i).ρ)) ≃ₗ[k] (∀ i, A ⟶ B i) where
  toFun φ i := Rep.ofHom (IntertwiningMap.directSumLinearEquiv A.ρ (fun i ↦ (B i).ρ) φ.hom i)
  invFun φ := Rep.ofHom ((IntertwiningMap.directSumLinearEquiv A.ρ (fun i ↦ (B i).ρ)).symm
    fun i ↦ (φ i).hom)
  left_inv φ := by simp
  right_inv φ := by simp
  map_add' φ ψ := funext fun i ↦ by simp [Rep.ofHom_add, Rep.add_hom]
  map_smul' r φ := funext fun i ↦ by simp [Rep.ofHom_smul, Rep.smul_hom]

/-- A component morphism evaluates to the corresponding coordinate in the direct sum. -/
@[simp]
theorem homDirectSumLinearEquiv_apply
    (φ : A ⟶ Rep.of (directSum fun i ↦ (B i).ρ)) (i : ι) (x : A) :
    (homDirectSumLinearEquiv A B φ i).hom x = φ.hom x i :=
  IntertwiningMap.directSumLinearEquiv_apply _ _ φ.hom i x

/-- The inverse assembles the supplied component morphisms. -/
@[simp]
theorem homDirectSumLinearEquiv_symm_apply (φ : ∀ i, A ⟶ B i) (x : A) (i : ι) :
    ((homDirectSumLinearEquiv A B).symm φ).hom x i = (φ i).hom x :=
  IntertwiningMap.directSumLinearEquiv_symm_apply _ _ (fun i ↦ (φ i).hom) x i

/-- Taking a component commutes with precomposition. -/
@[simp]
theorem homDirectSumLinearEquiv_comp {A' : Rep.{max v w} k G} (f : A' ⟶ A)
    (φ : A ⟶ Rep.of (directSum fun i ↦ (B i).ρ)) (i : ι) :
    homDirectSumLinearEquiv A' B (f ≫ φ) i =
      f ≫ homDirectSumLinearEquiv A B φ i := by
  ext x
  simp

section Functor

variable {k G C : Type*} [Semiring k] [Monoid G] [Category C] {ι : Type v}

/-- **The direct sum of a family of functors** `F i : C ⥤ Rep k G`: it sends `A` to the direct sum
of the representations `(F i).obj A`, and it acts on morphisms summand by summand. -/
-- Reducible, like Mathlib's `Rep.resFunctor`: elements of `(directSumFunctor F).obj A` are then
-- read as elements of the direct sum, and `simp` evaluates the action on morphisms by the lemmas
-- on `IntertwiningMap.directSumMap`.
noncomputable abbrev directSumFunctor (F : ι → C ⥤ Rep.{w} k G) : C ⥤ Rep.{max v w} k G where
  obj A := of (directSum fun i ↦ ((F i).obj A).ρ)
  map φ := ofHom (IntertwiningMap.directSumMap fun i ↦ ((F i).map φ).hom)
  map_id A := by
    simp only [CategoryTheory.Functor.map_id, hom_id, IntertwiningMap.directSumMap_id, ofHom_id]
  map_comp φ ψ := by
    simp only [CategoryTheory.Functor.map_comp, hom_comp, IntertwiningMap.directSumMap_comp,
      ofHom_comp]

/-- The direct sum of functors acts on morphisms componentwise. -/
theorem directSumFunctor_map_hom_apply (F : ι → C ⥤ Rep.{w} k G) {A B : C} (φ : A ⟶ B)
    (x : ⨁ i, (F i).obj A) (i : ι) :
    ((directSumFunctor F).map φ).hom x i = ((F i).map φ).hom (x i) := by
  simp

/-- The direct sum of functors sends `x` in summand `i` to `(F i).map φ x` in summand `i`. -/
theorem directSumFunctor_map_hom_lof [DecidableEq ι] (F : ι → C ⥤ Rep.{w} k G) {A B : C}
    (φ : A ⟶ B) (i : ι) (x : (F i).obj A) :
    ((directSumFunctor F).map φ).hom (lof k ι (fun i ↦ (F i).obj A) i x) =
      lof k ι (fun i ↦ (F i).obj B) i (((F i).map φ).hom x) := by
  simp

/-- **Congruence for a direct sum of functors**: a family of natural isomorphisms `e i : F i ≅ E i`
induces a natural isomorphism of the direct sums, acting summand by summand. -/
noncomputable def directSumFunctorCongr {F E : ι → C ⥤ Rep.{w} k G} (e : ∀ i, F i ≅ E i) :
    directSumFunctor F ≅ directSumFunctor E :=
  NatIso.ofComponents
    (fun A ↦ mkIso (directSumEquivCongr fun i ↦ equivOfIso ((e i).app A))) fun {A B} φ ↦ by
      refine hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ ?_))
      simp

/-- `Rep.directSumFunctorCongr` acts componentwise. -/
@[simp]
theorem directSumFunctorCongr_hom_app_hom_apply {F E : ι → C ⥤ Rep.{w} k G} (e : ∀ i, F i ≅ E i)
    (A : C) (x : ⨁ i, (F i).obj A) (i : ι) :
    ((directSumFunctorCongr e).hom.app A).hom x i = ((e i).hom.app A).hom (x i) :=
  directSumEquivCongr_apply (fun i ↦ equivOfIso ((e i).app A)) x i

/-- The inverse of `Rep.directSumFunctorCongr` acts componentwise. -/
@[simp]
theorem directSumFunctorCongr_inv_app_hom_apply {F E : ι → C ⥤ Rep.{w} k G} (e : ∀ i, F i ≅ E i)
    (A : C) (x : ⨁ i, (E i).obj A) (i : ι) :
    ((directSumFunctorCongr e).inv.app A).hom x i = ((e i).inv.app A).hom (x i) :=
  directSumEquivCongr_symm_apply (fun i ↦ equivOfIso ((e i).app A)) x i

/-- `Rep.directSumFunctorCongr` sends `x` in summand `i` to `(e i).hom x` in summand `i`. -/
@[simp]
theorem directSumFunctorCongr_hom_app_hom_lof [DecidableEq ι] {F E : ι → C ⥤ Rep.{w} k G}
    (e : ∀ i, F i ≅ E i) (A : C) (i : ι) (x : (F i).obj A) :
    ((directSumFunctorCongr e).hom.app A).hom (lof k ι (fun i ↦ (F i).obj A) i x) =
      lof k ι (fun i ↦ (E i).obj A) i (((e i).hom.app A).hom x) :=
  directSumEquivCongr_lof (fun i ↦ equivOfIso ((e i).app A)) i x

/-- The inverse of `Rep.directSumFunctorCongr` sends `x` in summand `i` to `(e i).inv x` in summand
`i`. -/
@[simp]
theorem directSumFunctorCongr_inv_app_hom_lof [DecidableEq ι] {F E : ι → C ⥤ Rep.{w} k G}
    (e : ∀ i, F i ≅ E i) (A : C) (i : ι) (x : (E i).obj A) :
    ((directSumFunctorCongr e).inv.app A).hom (lof k ι (fun i ↦ (E i).obj A) i x) =
      lof k ι (fun i ↦ (F i).obj A) i (((e i).inv.app A).hom x) := by
  have hx : ((e i).hom.app A).hom (((e i).inv.app A).hom x) = x :=
    hom_inv_apply _ _ ((e i).app A) x
  have h := directSumFunctorCongr_hom_app_hom_lof e A i (((e i).inv.app A).hom x)
  rw [hx] at h
  rw [← h]
  exact inv_hom_apply _ _ ((directSumFunctorCongr e).app A) _

end Functor

end Rep
