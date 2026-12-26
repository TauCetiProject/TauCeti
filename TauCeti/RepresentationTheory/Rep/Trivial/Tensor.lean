/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Rep.TensorInvariant
import TauCeti.Algebra.Category.ModuleCat.LinearFunctor
import TauCeti.RepresentationTheory.Rep.Trivial.Basic

/-!
# Linear functors and tensor products with a trivial representation

Let `M` be a finite projective `k`-module with trivial action of `G`, and let `A` be a
representation of `G` over `k`. For each `k`-linear functor `F` from representations to `k`-modules,
the maps `F(A) → F(M ⊗ A)` induced by `a ↦ m ⊗ a` give an isomorphism

`M ⊗ F(A) ≃ F(M ⊗ A)`,

natural in `M` and in `A`. For `F = Hⁿ(G, -)` this computes the cohomology of `M ⊗ A`. The typical
case is a torus that splits over a quadratic extension `E` and on whose cocharacter lattice `M` the
nontrivial automorphism `σ` acts by `-1`; then `A` is `Eˣ` with the action `x ↦ σ(x)⁻¹`.

## Main definitions

* `Rep.trivialTensorMk`: the morphism `a ↦ m ⊗ a` from `A` to `M ⊗ A`.
* `Rep.trivialTensorComparison`: the map `M ⊗ F(A) → F(M ⊗ A)`.
* `Rep.trivialTensorEquiv`: this map as an isomorphism, for finite projective `M`.

## Main results

* `Rep.trivialTensorComparison_naturality_left`, `Rep.trivialTensorComparison_naturality_right`:
  the comparison map is natural in `M` and in `A`.
-/

public section

universe w u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable (M : Type u) [AddCommGroup M] [Module k M] (A : Rep.{u} k G)

/-- The morphism `a ↦ m ⊗ a` from `A` to `M ⊗ A`, where `G` acts trivially on `M`. It is linear
in `m`. This is `Rep.tensorInvariant` for the invariant vector `m`, with the factors exchanged. -/
noncomputable def trivialTensorMk : M →ₗ[k] (A ⟶ trivial k G M ⊗ A) where
  toFun m := tensorInvariant A (⟨m, fun _ ↦ rfl⟩ : (trivial k G M).ρ.invariants) ≫
    (β_ A (trivial k G M)).hom
  map_add' m n := (congrArg (· ≫ (β_ A (trivial k G M)).hom) (tensorInvariant_add A
    (⟨m, fun _ ↦ rfl⟩ : (trivial k G M).ρ.invariants) ⟨n, fun _ ↦ rfl⟩)).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' c m := (congrArg (· ≫ (β_ A (trivial k G M)).hom) (tensorInvariant_smul A c
    (⟨m, fun _ ↦ rfl⟩ : (trivial k G M).ρ.invariants))).trans (Linear.smul_comp _ _ _ _ _ _)

variable {M A}

theorem trivialTensorMk_apply (m : M) :
    trivialTensorMk M A m = tensorInvariant A (⟨m, fun _ ↦ rfl⟩ : (trivial k G M).ρ.invariants) ≫
      (β_ A (trivial k G M)).hom :=
  (rfl)

@[simp]
theorem trivialTensorMk_hom_apply (m : M) (a : A) :
    (dsimp% ((trivialTensorMk M A m).hom a)) = m ⊗ₜ[k] a :=
  TauCeti.Rep.tensorInvariant_braiding_hom_apply _ a

/-- The morphism `a ↦ m ⊗ a` followed by the map of a linear map `f` is `a ↦ f m ⊗ a`. -/
@[reassoc (attr := simp)]
theorem trivialTensorMk_comp_whiskerRight {N : Type u} [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (m : M) :
    trivialTensorMk M A m ≫ (trivialFunctor k G).map (ModuleCat.ofHom f) ▷ A =
      trivialTensorMk N A (f m) := by
  rw [trivialTensorMk_apply, trivialTensorMk_apply, Category.assoc,
    ← BraidedCategory.braiding_naturality_right, ← Category.assoc,
    tensorInvariant_comp_whiskerLeft _ _ _ ⟨f m, fun _ ↦ rfl⟩ rfl]
  -- `trivialFunctor` sends `N` to `trivial k G N` by definition.
  rfl

/-- The morphisms `a ↦ m ⊗ a` are natural in the representation. -/
@[reassoc (attr := simp)]
theorem trivialTensorMk_comp_whiskerLeft {B : Rep.{u} k G} (φ : A ⟶ B) (m : M) :
    trivialTensorMk M A m ≫ trivial k G M ◁ φ = φ ≫ trivialTensorMk M B m := by
  rw [trivialTensorMk_apply, trivialTensorMk_apply, Category.assoc,
    hom_comp_tensorInvariant_braiding]

/-- For `M = k` the morphism `a ↦ 1 ⊗ a` is the inverse of the left unitor. -/
private theorem trivialTensorMk_one : trivialTensorMk k A 1 = (λ_ A).inv := by
  ext a
  simp

/-- The morphism `a ↦ m ⊗ a` is the inverse unitor followed by the map of `r ↦ r • m`. -/
private theorem leftUnitor_inv_comp_toSpanSingleton (m : M) :
    (λ_ A).inv ≫ (trivialFunctor k G).map (ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)) ▷ A =
      trivialTensorMk M A m := by
  rw [← trivialTensorMk_one]
  exact (trivialTensorMk_comp_whiskerRight _ _).trans (by simp)

section Comparison

variable (M A) (F : Rep.{u} k G ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]

/-- The map `M ⊗ F(A) → F(M ⊗ A)` that sends `m ⊗ c` to the image of `c` under `F(a ↦ m ⊗ a)`. -/
noncomputable def trivialTensorComparison : M ⊗[k] F.obj A →ₗ[k] F.obj (trivial k G M ⊗ A) :=
  TensorProduct.lift ((ModuleCat.homLinearEquiv (S := k)).toLinearMap ∘ₗ F.mapLinearMap k ∘ₗ
    trivialTensorMk M A)

variable {M A}

@[simp]
theorem trivialTensorComparison_tmul (m : M) (c : F.obj A) :
    trivialTensorComparison M A F (m ⊗ₜ c) = F.map (trivialTensorMk M A m) c :=
  (rfl)

variable (M A) in
/-- The isomorphism `M ⊗ F(A) ≃ F(k ⊗ A) ⊗ M` given by the symmetry and the left unitor. -/
private noncomputable def tensorUnitEquiv :
    M ⊗[k] F.obj A ≃ₗ[k] (trivialFunctor k G ⋙ tensorRight A ⋙ F).obj (ModuleCat.of k k) ⊗[k] M :=
  TensorProduct.comm k M (F.obj A) ≪≫ₗ (F.mapIso (λ_ A).symm).toLinearEquiv.rTensor M

/-- The comparison map is the tensor map of the linear functor `N ↦ F(N ⊗ A)` on modules. -/
private theorem trivialTensorComparison_eq_tensorMap (x : M ⊗[k] F.obj A) :
    trivialTensorComparison M A F x =
      (trivialFunctor k G ⋙ tensorRight A ⋙ F).tensorMap (ModuleCat.of k M)
        (tensorUnitEquiv M A F x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c =>
    rw [trivialTensorComparison_tmul, ← leftUnitor_inv_comp_toSpanSingleton, F.map_comp,
      ModuleCat.comp_apply]
    exact (Functor.tensorMap_tmul _ _ _ _).symm

/-- The comparison map is natural in the trivial factor. -/
theorem trivialTensorComparison_naturality_left {N : Type u} [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (x : M ⊗[k] F.obj A) :
    trivialTensorComparison N A F (f.rTensor (F.obj A) x) =
      F.map ((trivialFunctor k G).map (ModuleCat.ofHom f) ▷ A)
        (trivialTensorComparison M A F x) := by
  rw [trivialTensorComparison_eq_tensorMap, trivialTensorComparison_eq_tensorMap]
  refine .trans (congrArg _ ?_) (Functor.tensorMap_naturality _ (ModuleCat.ofHom f) _)
  have h : (tensorUnitEquiv N A F).toLinearMap ∘ₗ f.rTensor (F.obj A) =
      f.lTensor _ ∘ₗ (tensorUnitEquiv M A F).toLinearMap :=
    TensorProduct.ext' fun m c ↦ by simp [tensorUnitEquiv]
  exact LinearMap.congr_fun h x

/-- The comparison map is natural in the representation. -/
theorem trivialTensorComparison_naturality_right {B : Rep.{u} k G} (φ : A ⟶ B)
    (x : M ⊗[k] F.obj A) :
    trivialTensorComparison M B F ((F.map φ).hom.lTensor M x) =
      F.map (trivial k G M ◁ φ) (trivialTensorComparison M A F x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c =>
    rw [LinearMap.lTensor_tmul, trivialTensorComparison_tmul, trivialTensorComparison_tmul,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← F.map_comp, ← F.map_comp,
      trivialTensorMk_comp_whiskerLeft]

variable (M A) [Module.Finite k M] [Module.Projective k M]

/-- For a finite projective module `M` with trivial action, the comparison map
`M ⊗ F(A) → F(M ⊗ A)` is bijective. -/
theorem trivialTensorComparison_bijective :
    Function.Bijective (trivialTensorComparison M A F) := by
  rw [funext (trivialTensorComparison_eq_tensorMap F)]
  exact (Functor.tensorMap_bijective _ (ModuleCat.of k M)).comp (tensorUnitEquiv M A F).bijective

/-- **A linear functor commutes with the tensor product by a finite projective module with trivial
action**: `M ⊗ F(A) ≃ F(M ⊗ A)`. -/
noncomputable def trivialTensorEquiv : M ⊗[k] F.obj A ≃ₗ[k] F.obj (trivial k G M ⊗ A) :=
  LinearEquiv.ofBijective (trivialTensorComparison M A F) (trivialTensorComparison_bijective M A F)

variable {M A}

@[simp]
theorem trivialTensorEquiv_apply (x : M ⊗[k] F.obj A) :
    trivialTensorEquiv M A F x = trivialTensorComparison M A F x :=
  (rfl)

end Comparison

end Rep
