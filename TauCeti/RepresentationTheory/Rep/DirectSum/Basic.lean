/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Direct sums of representations

An intertwining map into a finite direct sum is determined by its components
(`Representation.IntertwiningMap.directSumLinearEquiv`, for carriers in arbitrary universes),
dually an intertwining map out of a direct sum is determined by its restrictions to the summands
(`Representation.IntertwiningMap.directSumLeftLinearEquiv`), and so is a morphism of `Rep`
(`Rep.homDirectSumLinearEquiv`). The resulting linear equivalences let
dimension computations use a concrete direct-sum representation without replacing it by a
categorical biproduct.

The natural identification with a dependent product conjugates the direct-sum action to the
componentwise action, so finite direct sums can also be studied through product linear maps.
For arbitrary index types, `Representation.directSumEquivCongr` lifts a family of equivalences to
an equivalence of direct sums, `Representation.directSumCompEquiv` identifies the restriction of a
direct sum with the direct sum of the restrictions, and with decidable equality
`Representation.tprodDirectSumLeftEquiv` lifts `TensorProduct.directSumLeft` to an equivalence of
representations distributing `Representation.tprod` over `Representation.directSum` on the left.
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

/-- Intertwining maps out of a direct sum are families of intertwining maps out of its summands.
The carriers may lie in different universes. -/
noncomputable def directSumLeftLinearEquiv {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    (σ : ∀ i, Representation k G (W i)) (τ : Representation k G V) :
    IntertwiningMap (directSum σ) τ ≃ₗ[k] ∀ i, IntertwiningMap (σ i) τ := by
  have hlof (i : ι) (g : G) (v : W i) :
      directSum σ g (DirectSum.lof k ι W i v) = DirectSum.lof k ι W i (σ i g v) := by
    ext j
    simp only [directSum_apply, DirectSum.lof_eq_of]
    by_cases h : i = j
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne i j _ (Ne.symm h)]
  exact
    { toFun f i := ⟨f.toLinearMap ∘ₗ DirectSum.lof k ι W i, fun g ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, coe_toLinearMap, ← hlof, f.isIntertwining]⟩
      invFun f := ⟨DirectSum.toModule k ι V fun i ↦ (f i).toLinearMap, fun g ↦
        DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun v ↦ by
          simp only [LinearMap.comp_apply, hlof, DirectSum.toModule_lof, coe_toLinearMap,
            (f i).isIntertwining]⟩
      left_inv f := ext <| DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun v ↦ by simp
      right_inv f := funext fun i ↦ ext <| LinearMap.ext fun v ↦ by simp
      map_add' _ _ := funext fun _ ↦ ext <| LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := funext fun _ ↦ ext <| LinearMap.ext fun _ ↦ by simp }

/-- The `i`-th summand intertwining map is the restriction along `DirectSum.lof`. -/
@[simp]
theorem directSumLeftLinearEquiv_apply {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    (σ : ∀ i, Representation k G (W i)) (τ : Representation k G V)
    (f : IntertwiningMap (directSum σ) τ) (i : ι) (v : W i) :
    directSumLeftLinearEquiv σ τ f i v = f (DirectSum.lof k ι W i v) := by
  simp [directSumLeftLinearEquiv]

/-- The inverse evaluates on the `i`-th summand by the `i`-th intertwining map. -/
@[simp]
theorem directSumLeftLinearEquiv_symm_lof {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    (σ : ∀ i, Representation k G (W i)) (τ : Representation k G V)
    (f : ∀ i, IntertwiningMap (σ i) τ) (i : ι) (v : W i) :
    (directSumLeftLinearEquiv σ τ).symm f (DirectSum.lof k ι W i v) = f i v := by
  rw [← directSumLeftLinearEquiv_apply σ τ, LinearEquiv.apply_symm_apply]

end Representation.IntertwiningMap

namespace Rep

universe v

variable {k G : Type*} [CommSemiring k] [Monoid G] {ι : Type v} [Finite ι]
  (A : Rep.{v} k G) (B : ι → Rep.{v} k G)

/-- Morphisms into a finite direct sum are families of morphisms into its summands. -/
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
theorem homDirectSumLinearEquiv_comp {A' : Rep.{v} k G} (f : A' ⟶ A)
    (φ : A ⟶ Rep.of (directSum fun i ↦ (B i).ρ)) (i : ι) :
    homDirectSumLinearEquiv A' B (f ≫ φ) i =
      f ≫ homDirectSumLinearEquiv A B φ i := by
  ext x
  simp

end Rep
