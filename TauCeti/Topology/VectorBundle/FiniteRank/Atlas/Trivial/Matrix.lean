/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Tensor
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Matrices of functions and trivial bundles

Let `X` be a topological space and `𝕜` a nontrivially normed field. A bundle map from the trivial
bundle of rank `m` over `X` to the trivial bundle of rank `n` is the same as an `n × m` matrix of
continuous functions on `X`, acting on the fibre over `x` by the matrix of its values at `x`
(`TauCeti.FiniteRankAtlas.trivialMatrixHom`). Matrix products correspond to composites, composition
of the entries with a continuous map to pullback, and Kronecker products to tensor products.

In particular an invertible matrix `u` of continuous functions gives an automorphism of a trivial
bundle (`TauCeti.FiniteRankAtlas.trivialGLIso`), and every automorphism arises from a unique `u`.
Over a weakly locally compact space, a path of invertible matrices gives a homotopy of
automorphisms.

## Main definitions

* `TauCeti.FiniteRankAtlas.trivialMatrixHom`: matrices of continuous functions as bundle maps.
* `TauCeti.FiniteRankAtlas.trivialGLIso`: invertible matrices of continuous functions as
  automorphisms of a trivial bundle.

## Main results

* `TauCeti.FiniteRankAtlas.pullbackMap_trivialMatrixHom`: compatibility with pullback.
* `TauCeti.FiniteRankAtlas.tensorHom_trivialMatrixHom_comp`: compatibility with tensor products.
* `TauCeti.FiniteRankAtlas.finiteRankAtlasHomotopic_trivialGLIso`: matrices joined by a path of
  invertible matrices give homotopic automorphisms.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open Bundle CategoryTheory Matrix
open scoped Kronecker

namespace TauCeti.FiniteRankAtlas

universe v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] {l m n p q : ℕ}

/-- Matrices with entries in `C(X, 𝕜)` are the bundle morphisms between trivial atlases of constant
ranks: the matrix `M` acts on the fibre over `x` by the matrix `M(x)` of its values at `x`. -/
-- The fibre of `trivial 𝕜 X (.const X n)` over `x` is `Fin n → 𝕜` only after unfolding `trivial`,
-- and the fibre of a pullback only after unfolding `pullback`. So in the lemmas below the
-- statements on matrices are applied to bundle maps by unification and not by rewriting.
def trivialMatrixHom : Matrix (Fin n) (Fin m) C(X, 𝕜) ≃+
    (trivial 𝕜 X (.const X m) ⟶ trivial 𝕜 X (.const X n)) :=
  AddEquiv.trans
    { toFun M := (⟨fun x ↦ (M.map (· x)).mulVecCLM, Matrix.continuous_mulVecCLM.comp
        (continuous_matrix fun i j ↦ (M i j).continuous)⟩ : C(X, (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)))
      invFun g := .of fun i j ↦ ⟨fun x ↦ g x (Pi.single j 1) i,
        (continuous_apply i).comp (g.continuous.clm_apply continuous_const)⟩
      left_inv M := by
        ext i j x
        simp
      right_inv g := by
        refine ContinuousMap.ext fun x ↦ ContinuousLinearMap.coe_injective <|
          LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring <| funext fun i ↦ ?_
        simp
      map_add' M N := by
        ext x v i
        simp [Matrix.map_add (fun f : C(X, 𝕜) ↦ f x) (fun _ _ ↦ by simp)] }
    (trivialConstHomAddEquiv m n).symm

/-- The morphism of a matrix of functions acts on the fibre over `x` by the matrix of values at
`x`. -/
@[simp] theorem fiberMap_trivialMatrixHom (M : Matrix (Fin n) (Fin m) C(X, 𝕜)) (x : X) :
    (trivialMatrixHom M).fiberMap x = (M.map (· x)).mulVecLin :=
  (fiberMap_trivialConstHomAddEquiv_symm _ x).trans (Matrix.toLinearMap_mulVecCLM _)

/-- The continuous linear map on the fibre over `x` given by the morphism of a matrix of functions
is multiplication by the matrix of values at `x`. -/
theorem fiberCLM_trivialMatrixHom_apply (M : Matrix (Fin n) (Fin m) C(X, 𝕜)) (x : X)
    (w : Fin m → 𝕜) : (trivialMatrixHom M).fiberCLM x w = M.map (· x) *ᵥ w :=
  -- By unification of the fibres, see `trivialMatrixHom`.
  (Hom.fiberCLM_apply (trivialMatrixHom M) x w).trans
    (LinearMap.congr_fun (fiberMap_trivialMatrixHom M x) w)

/-- The entries of the matrix of a morphism of trivial bundles are the coordinates of the images of
the standard basis vectors. -/
@[simp] theorem trivialMatrixHom_symm_apply
    (f : trivial 𝕜 X (.const X m) ⟶ trivial 𝕜 X (.const X n)) (i : Fin n) (j : Fin m) (x : X) :
    trivialMatrixHom.symm f i j x = f.fiberMap x (Pi.single j 1 : Fin m → 𝕜) i :=
  congrFun (LinearMap.congr_fun (coe_trivialConstHomAddEquiv_apply f x) (Pi.single j 1)) i

/-- The morphism of the identity matrix is the identity. -/
@[simp] theorem trivialMatrixHom_one :
    trivialMatrixHom (1 : Matrix (Fin n) (Fin n) C(X, 𝕜)) = 𝟙 _ :=
  hom_ext fun x ↦ by
    rw [fiberMap_trivialMatrixHom, fiberMap_id, Matrix.map_one _ (by simp) (by simp)]
    -- By unification of the fibres, see `trivialMatrixHom`.
    exact Matrix.mulVecLin_one

/-- The morphism of a product of matrices is the composite of their morphisms. -/
@[simp] theorem trivialMatrixHom_mul (M : Matrix (Fin n) (Fin m) C(X, 𝕜))
    (N : Matrix (Fin m) (Fin l) C(X, 𝕜)) :
    trivialMatrixHom (M * N) = trivialMatrixHom N ≫ trivialMatrixHom M :=
  hom_ext fun x ↦ by
    have h : (M * N).map (· x) = M.map (· x) * N.map (· x) :=
      Matrix.map_mul (f := FunLike.evalRingHom C(X, 𝕜) x)
    rw [fiberMap_trivialMatrixHom, h, fiberMap_comp]
    -- By unification of the fibres, see `trivialMatrixHom`.
    exact (Matrix.mulVecLin_mul _ _).trans <| congrArg₂ LinearMap.comp
      (fiberMap_trivialMatrixHom M x).symm (fiberMap_trivialMatrixHom N x).symm

/-- The pullback along `f` of the morphism of a matrix of functions is the morphism of the matrix
of their composites with `f`. -/
@[simp] theorem pullbackMap_trivialMatrixHom (f : C(X, Y)) (M : Matrix (Fin n) (Fin m) C(Y, 𝕜)) :
    pullbackMap f (trivialMatrixHom M) = trivialMatrixHom (M.map (·.comp f)) :=
  -- By unification of the fibres of the pullback, see `trivialMatrixHom`.
  hom_ext fun x ↦ (fiberMap_pullbackMap f _ x).trans <|
    (fiberMap_trivialMatrixHom M (f x)).trans (fiberMap_trivialMatrixHom (M.map (·.comp f)) x).symm

/-- The tensor product of the morphisms of two matrices of functions is the morphism of their
Kronecker product, under the identification of a tensor product of trivial bundles with a trivial
bundle. -/
theorem tensorHom_trivialMatrixHom_comp (M : Matrix (Fin n) (Fin m) C(X, 𝕜))
    (N : Matrix (Fin q) (Fin p) C(X, 𝕜)) :
    tensorHom (trivialMatrixHom M) (trivialMatrixHom N) ≫
        (tensorTrivialIso (.const X n) (.const X q)).hom =
      (tensorTrivialIso (.const X m) (.const X p)).hom ≫
        trivialMatrixHom (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)) := by
  -- The identifications of the trivial bundles are the identity on fibres that agree after
  -- unfolding the products of constant functions.
  have hT (r s : LocallyConstant X ℕ) (x : X) (w) :
      (tensorTrivialIso (𝕜 := 𝕜) r s).hom.fiberMap x w = w :=
    (Hom.fiberCLM_apply _ x w).symm.trans
      (DFunLike.congr_fun (fiberCLM_tensorTrivialIso_hom r s x) w)
  refine hom_ext fun x ↦ LinearMap.ext fun v ↦ ?_
  have hMN : reindex finProdFinEquiv finProdFinEquiv (M.map (· x) ⊗ₖ N.map (· x)) =
      (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)).map (· x) :=
    congrArg (reindex finProdFinEquiv finProdFinEquiv)
      (map_kronecker M N (FunLike.evalRingHom C(X, 𝕜) x)).symm
  -- Both sides multiply `v` by the matrix of values at `x` of the Kronecker product.
  have hl : (tensorHom (trivialMatrixHom M) (trivialMatrixHom N)).fiberMap x v =
      (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)).map (· x) *ᵥ v :=
    ((Hom.fiberCLM_apply _ x v).symm.trans
      (DFunLike.congr_fun (fiberCLM_tensorHom _ _ x) v)).trans <|
        (ContinuousLinearMap.kronecker_apply_eq_mulVec (fiberCLM_trivialMatrixHom_apply M x)
          (fiberCLM_trivialMatrixHom_apply N x) v).trans (congrArg (· *ᵥ v) hMN)
  have hr : (trivialMatrixHom (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N))).fiberMap x v =
      (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)).map (· x) *ᵥ v :=
    LinearMap.congr_fun (fiberMap_trivialMatrixHom _ x) v
  -- The identifications before and after these maps do nothing, by `hT`.
  refine (LinearMap.congr_fun (fiberMap_comp _ _ x) v).trans <|
    (hT _ _ x _).trans <| Eq.trans ?_ (LinearMap.congr_fun (fiberMap_comp _ _ x) v).symm
  exact hl.trans <| hr.symm.trans <|
    congrArg ((trivialMatrixHom (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N))).fiberMap x)
      (hT _ _ x v).symm

/-- The automorphism of the trivial bundle of rank `n` given by an invertible matrix of continuous
functions. -/
def trivialGLIso (u : GL (Fin n) C(X, 𝕜)) :
    trivial 𝕜 X (.const X n) ≅ trivial 𝕜 X (.const X n) where
  hom := trivialMatrixHom u
  inv := trivialMatrixHom ↑u⁻¹
  hom_inv_id := by rw [← trivialMatrixHom_mul, Units.inv_mul, trivialMatrixHom_one]
  inv_hom_id := by rw [← trivialMatrixHom_mul, Units.mul_inv, trivialMatrixHom_one]

@[simp] theorem trivialGLIso_hom (u : GL (Fin n) C(X, 𝕜)) :
    (trivialGLIso u).hom = trivialMatrixHom u := (rfl)

@[simp] theorem trivialGLIso_inv (u : GL (Fin n) C(X, 𝕜)) :
    (trivialGLIso u).inv = trivialMatrixHom ↑u⁻¹ := (rfl)

@[simp] theorem trivialGLIso_one : trivialGLIso (1 : GL (Fin n) C(X, 𝕜)) = Iso.refl _ :=
  Iso.ext (by simp)

/-- The automorphism of a product of matrices is the composite of their automorphisms. -/
@[simp] theorem trivialGLIso_mul (u v : GL (Fin n) C(X, 𝕜)) :
    trivialGLIso (u * v) = trivialGLIso v ≪≫ trivialGLIso u :=
  Iso.ext (by simp)

/-- Every automorphism of a trivial bundle of constant rank is given by an invertible matrix of
continuous functions. -/
theorem trivialGLIso_surjective :
    Function.Surjective (trivialGLIso (𝕜 := 𝕜) (X := X) (n := n)) := fun e ↦
  ⟨⟨trivialMatrixHom.symm e.hom, trivialMatrixHom.symm e.inv,
    trivialMatrixHom.injective (by simp),
    trivialMatrixHom.injective (by simp)⟩, Iso.ext (by simp)⟩

/-- An invertible matrix of continuous functions is determined by its automorphism. -/
theorem trivialGLIso_injective :
    Function.Injective (trivialGLIso (𝕜 := 𝕜) (X := X) (n := n)) := fun _ _ h ↦
  Units.ext (trivialMatrixHom.injective (congrArg Iso.hom h))

/-- **Paths of invertible matrices are homotopies of automorphisms.** Over a weakly locally
compact space, the automorphisms of a trivial bundle given by two invertible matrices joined by a
path of invertible matrices are homotopic through isomorphisms. -/
theorem finiteRankAtlasHomotopic_trivialGLIso [WeaklyLocallyCompactSpace X]
    {u v : GL (Fin n) C(X, 𝕜)} (h : Joined u v) :
    (trivialGLIso u).FiniteRankAtlasHomotopic (trivialGLIso v) := by
  obtain ⟨γ⟩ := h
  obtain ⟨W, hW⟩ := ContinuousMap.exists_evalGL_prodMk_eq ⟨γ, γ.continuous⟩
  have hW (x : X) (t : unitInterval) : W.val.map (· (x, t)) = (γ t).val.map (· x) := by
    ext i j
    simpa using congr(($(hW x t)).val i j)
  -- By unification of the fibres, see `trivialMatrixHom`.
  refine ⟨trivialGLIso W, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (fiberMap_trivialMatrixHom _ _).trans <|
      (congrArg Matrix.mulVecLin ((hW x 0).trans (by rw [γ.source]))).trans
        (fiberMap_trivialMatrixHom _ _).symm
  · exact (fiberMap_trivialMatrixHom _ _).trans <|
      (congrArg Matrix.mulVecLin ((hW x 1).trans (by rw [γ.target]))).trans
        (fiberMap_trivialMatrixHom _ _).symm

end TauCeti.FiniteRankAtlas
