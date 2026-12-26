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
import Mathlib.RingTheory.Finiteness.Projective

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

/-- The contraction `M ⊗ A ⟶ A` of a linear form on `M`. -/
private noncomputable def trivialTensorContract (f : M →ₗ[k] k) : trivial k G M ⊗ A ⟶ A :=
  (trivialFunctor k G).map (ModuleCat.ofHom f) ▷ A ≫ (λ_ A).hom

private theorem trivialTensorContract_hom_tmul (f : M →ₗ[k] k) (m : M) (a : A) :
    (trivialTensorContract (A := A) f).hom (m ⊗ₜ[k] a) = f m • a := by
  simp [trivialTensorContract]

private theorem trivialTensorMk_comp_contract (f : M →ₗ[k] k) (m : M) :
    trivialTensorMk M A m ≫ trivialTensorContract f = f m • 𝟙 A := by
  ext a
  trans (trivialTensorContract f).hom (m ⊗ₜ[k] a)
  · simp
  · rw [trivialTensorContract_hom_tmul]
    simp [Rep.smul_hom]

private theorem sum_contract_comp_mk {ι : Type*} [Fintype ι] {x : ι → M} {f : ι → M →ₗ[k] k}
    (h : ∀ m, ∑ i, f i m • x i = m) :
    ∑ i, trivialTensorContract (A := A) (f i) ≫ trivialTensorMk M A (x i) =
      𝟙 (trivial k G M ⊗ A) := by
  ext1
  refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun m a ↦ ?_)
  have hs : (∑ i, trivialTensorContract (A := A) (f i) ≫ trivialTensorMk M A (x i)).hom
      (m ⊗ₜ[k] a) = ∑ i, x i ⊗ₜ[k] (f i m • a) := by
    rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, trivialTensorContract_hom_tmul]
    exact trivialTensorMk_hom_apply _ _
  refine hs.trans ?_
  simp_rw [← TensorProduct.smul_tmul]
  rw [← TensorProduct.sum_tmul, h, Rep.hom_id]
  exact (Representation.IntertwiningMap.id_apply _ _).symm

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

/-- The comparison map is natural in the trivial factor. -/
theorem trivialTensorComparison_naturality_left {N : Type u} [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (x : M ⊗[k] F.obj A) :
    trivialTensorComparison N A F (f.rTensor (F.obj A) x) =
      F.map ((trivialFunctor k G).map (ModuleCat.ofHom f) ▷ A)
        (trivialTensorComparison M A F x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c =>
    rw [LinearMap.rTensor_tmul, trivialTensorComparison_tmul, trivialTensorComparison_tmul,
      ← trivialTensorMk_comp_whiskerRight f m, F.map_comp, ModuleCat.comp_apply]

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
  obtain ⟨n, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective k M
  let x : Fin n → M := fun i ↦ p fun j ↦ if i = j then 1 else 0
  let f : Fin n → M →ₗ[k] k := fun i ↦ LinearMap.proj i ∘ₗ s
  have h (m : M) : ∑ i, f i m • x i = m :=
    (LinearMap.pi_apply_eq_sum_univ p (s m)).symm.trans (LinearMap.congr_fun hps m)
  let q : F.obj (trivial k G M ⊗ A) →ₗ[k] M ⊗[k] F.obj A :=
    ∑ i, TensorProduct.mk k M (F.obj A) (x i) ∘ₗ (F.map (trivialTensorContract (f i))).hom
  refine Function.bijective_iff_has_inverse.2 ⟨q, fun t ↦ ?_, fun c ↦ ?_⟩
  · induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul m c =>
      have hc (i : Fin n) : F.map (trivialTensorContract (f i))
          (F.map (trivialTensorMk M A m) c) = f i m • c := by
        rw [← ModuleCat.comp_apply, ← F.map_comp, trivialTensorMk_comp_contract, F.map_smul,
          F.map_id]
        simp
      calc q (trivialTensorComparison M A F (m ⊗ₜ c))
          = ∑ i, x i ⊗ₜ[k] (f i m • c) := by
            rw [trivialTensorComparison_tmul, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i ⊗ₜ[k] ·) (hc i)
        _ = m ⊗ₜ c := by
            simp_rw [← TensorProduct.smul_tmul]
            rw [← TensorProduct.sum_tmul, h]
  · have hc := congr($(sum_contract_comp_mk (A := A) h))
    rw [LinearMap.sum_apply, map_sum]
    calc ∑ i, trivialTensorComparison M A F (x i ⊗ₜ F.map (trivialTensorContract (f i)) c)
        = ∑ i, F.map (trivialTensorContract (f i) ≫ trivialTensorMk M A (x i)) c :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [trivialTensorComparison_tmul, F.map_comp, ModuleCat.comp_apply]
      _ = F.map (∑ i, trivialTensorContract (f i) ≫ trivialTensorMk M A (x i)) c := by
          rw [F.map_sum]
          exact ((LinearMap.congr_fun (ModuleCat.hom_sum _ _) c).trans
            (LinearMap.sum_apply _ _ _)).symm
      _ = c := by rw [hc, F.map_id, ModuleCat.id_apply]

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
