/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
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

A bundle `B` which is a direct summand of a trivial bundle, through `i : B ⟶ 𝕜ⁿ` and
`r : 𝕜ⁿ ⟶ B` with `i ≫ r = 𝟙 B`, is described by the idempotent matrix `e` of the projection
`r ≫ i`: the sections of `B` are the column range of `e`, the rank of `B` at `x` is the rank of
`e(x)`, and tensor products of summands correspond to Kronecker products of matrices.

## Main definitions

* `TauCeti.FiniteRankAtlas.trivialMatrixHom`: matrices of continuous functions as bundle maps.
* `TauCeti.FiniteRankAtlas.trivialGLIso`: invertible matrices of continuous functions as
  automorphisms of a trivial bundle.
* `TauCeti.FiniteRankAtlas.Section.equivRangeMulVecLin`: the sections of a direct summand of a
  trivial bundle as the column range of an idempotent matrix.

## Main results

* `TauCeti.FiniteRankAtlas.pullbackMap_trivialMatrixHom`: compatibility with pullback.
* `TauCeti.FiniteRankAtlas.tensorHom_trivialMatrixHom_comp`: compatibility with tensor products.
* `TauCeti.FiniteRankAtlas.rank_eq_rank_map_of_split`: the rank of a direct summand of a trivial
  bundle is the rank of its idempotent matrix.
* `TauCeti.FiniteRankAtlas.exists_split_tensor`: the tensor product of two direct summands of
  trivial bundles is the direct summand of the Kronecker product of their matrices.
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

/-- On sections, the morphism of a matrix of functions is matrix-vector multiplication. -/
@[simp] theorem trivialConstSectionEquiv_map_trivialMatrixHom (M : Matrix (Fin n) (Fin m) C(X, 𝕜))
    (s : (trivial 𝕜 X (.const X m)).Section) :
    trivialConstSectionEquiv n (Section.map (trivialMatrixHom M) s) =
      M *ᵥ trivialConstSectionEquiv m s := by
  ext i x
  rw [trivialConstSectionEquiv_apply_apply, Section.map_apply, fiberMap_trivialMatrixHom]
  simp only [Matrix.mulVec, dotProduct, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_mul,
    Pi.mul_apply, trivialConstSectionEquiv_apply_apply]
  -- By unification of the fibres, see `trivialMatrixHom`.
  rfl

section Split

/-! ### Direct summands of trivial bundles -/

variable {B D : FiniteRankAtlas 𝕜 X} {i : B ⟶ trivial 𝕜 X (.const X n)}
  {r : trivial 𝕜 X (.const X n) ⟶ B} {e : Matrix (Fin n) (Fin n) C(X, 𝕜)}

/-- If a bundle `B` is a direct summand of the trivial bundle of rank `n`, with projection
`r ≫ i` given by the matrix `e`, then the sections of `B` are the column range of `e`. -/
noncomputable def Section.equivRangeMulVecLin (hir : i ≫ r = 𝟙 B)
    (hri : r ≫ i = trivialMatrixHom e) : B.Section ≃ₗ[C(X, 𝕜)] LinearMap.range e.mulVecLin :=
  have hinv : Function.LeftInverse (Section.map r) (Section.map i) := fun s ↦ by
    rw [← LinearMap.comp_apply, ← Section.map_comp, hir, Section.map_id, LinearMap.id_apply]
  (LinearEquiv.ofInjective ((trivialConstSectionEquiv n).toLinearMap ∘ₗ Section.map i)
    ((trivialConstSectionEquiv n).injective.comp hinv.injective)).trans <| .ofEq _ _ <| by
      have h : e.mulVecLin ∘ₗ (trivialConstSectionEquiv n).toLinearMap =
          ((trivialConstSectionEquiv n).toLinearMap ∘ₗ Section.map i) ∘ₗ Section.map r := by
        rw [LinearMap.comp_assoc, ← Section.map_comp, hri]
        exact LinearMap.ext fun s ↦ (trivialConstSectionEquiv_map_trivialMatrixHom e s).symm
      rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hinv.surjective), ← h,
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The column attached to a section of `B` is the section it defines of the trivial bundle. -/
@[simp] theorem Section.coe_equivRangeMulVecLin_apply (hir : i ≫ r = 𝟙 B)
    (hri : r ≫ i = trivialMatrixHom e) (s : B.Section) :
    (Section.equivRangeMulVecLin hir hri s : Fin n → C(X, 𝕜)) =
      trivialConstSectionEquiv n (Section.map i s) :=
  (rfl)

/-- The section of `B` attached to a column in the range of `e` is the projection to `B` of the
section it defines of the trivial bundle. -/
@[simp] theorem Section.equivRangeMulVecLin_symm_apply (hir : i ≫ r = 𝟙 B)
    (hri : r ≫ i = trivialMatrixHom e) (v : LinearMap.range e.mulVecLin) :
    (Section.equivRangeMulVecLin hir hri).symm v =
      Section.map r ((trivialConstSectionEquiv n).symm v) := by
  obtain ⟨s, rfl⟩ := (Section.equivRangeMulVecLin hir hri).surjective v
  rw [LinearEquiv.symm_apply_apply, Section.coe_equivRangeMulVecLin_apply,
    LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← Section.map_comp, hir, Section.map_id,
    LinearMap.id_apply]

/-- If a bundle `B` is a direct summand of a trivial bundle, with projection `r ≫ i` given by the
matrix `e`, then the rank of `B` at `x` is the rank of the matrix of values of `e` at `x`. -/
theorem rank_eq_rank_map_of_split (hir : i ≫ r = 𝟙 B) (hri : r ≫ i = trivialMatrixHom e)
    (x : X) : B.rank x = Matrix.rank (e.map (· x)) := by
  have hx : Function.LeftInverse (r.fiberMap x) (i.fiberMap x) := fun v ↦ by
    rw [← LinearMap.comp_apply, ← fiberMap_comp, hir, fiberMap_id, LinearMap.id_apply]
  have hrank : Module.finrank 𝕜 (LinearMap.range (i.fiberMap x ∘ₗ r.fiberMap x)) = B.rank x := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hx.surjective),
      LinearMap.finrank_range_of_inj hx.injective, Module.finrank_fin_fun]
  have he : (e.map (· x)).mulVecLin = i.fiberMap x ∘ₗ r.fiberMap x := by
    rw [← fiberMap_comp, hri, fiberMap_trivialMatrixHom]
  rw [← Matrix.finrank_range_mulVecLin, he]
  -- By unification of the fibres, see `trivialMatrixHom`.
  exact hrank.symm

/-- If `B` and `D` are direct summands of trivial bundles, with projections given by the matrices
`e` and `f`, then `B ⊗ D` is a direct summand of a trivial bundle, with projection given by the
Kronecker product of `e` and `f`. -/
theorem exists_split_tensor {j : D ⟶ trivial 𝕜 X (.const X m)}
    {s : trivial 𝕜 X (.const X m) ⟶ D} {f : Matrix (Fin m) (Fin m) C(X, 𝕜)}
    (hir : i ≫ r = 𝟙 B) (hri : r ≫ i = trivialMatrixHom e)
    (hjs : j ≫ s = 𝟙 D) (hsj : s ≫ j = trivialMatrixHom f) :
    ∃ (k : tensor B D ⟶ trivial 𝕜 X (.const X (n * m)))
      (t : trivial 𝕜 X (.const X (n * m)) ⟶ tensor B D), k ≫ t = 𝟙 _ ∧
        t ≫ k = trivialMatrixHom (reindex finProdFinEquiv finProdFinEquiv (e ⊗ₖ f)) := by
  -- The product of two constant functions is constant by definition.
  let τ : tensor (trivial 𝕜 X (.const X n)) (trivial 𝕜 X (.const X m)) ≅
      trivial 𝕜 X (.const X (n * m)) := tensorTrivialIso (.const X n) (.const X m)
  have hτ : tensorHom (trivialMatrixHom e) (trivialMatrixHom f) ≫ τ.hom =
      τ.hom ≫ trivialMatrixHom (reindex finProdFinEquiv finProdFinEquiv (e ⊗ₖ f)) :=
    tensorHom_trivialMatrixHom_comp e f
  refine ⟨tensorHom i j ≫ τ.hom, τ.inv ≫ tensorHom r s, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, hir, hjs, id_tensorHom_id]
  · rw [Category.assoc, ← Category.assoc (tensorHom r s), tensorHom_comp_tensorHom, hri, hsj, hτ,
      Iso.inv_hom_id_assoc]

end Split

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
