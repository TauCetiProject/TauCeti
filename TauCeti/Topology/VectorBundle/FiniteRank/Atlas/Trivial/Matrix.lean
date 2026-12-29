/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Tensor

/-!
# Matrices of functions and trivial bundles

Let `X` be a topological space and `𝕜` a nontrivially normed field. A bundle map from the trivial
bundle of rank `m` over `X` to the trivial bundle of rank `n` is the same as an `n × m` matrix of
continuous functions on `X`, acting on the fibre over `x` by the matrix of its values at `x`
(`TauCeti.FiniteRankAtlas.trivialMatrixHom`). Matrix products correspond to composites, composition
of the entries with a continuous map to pullback, and Kronecker products to tensor products.

In particular an invertible matrix `u` of continuous functions gives an automorphism of a trivial
bundle (`TauCeti.FiniteRankAtlas.trivialGLIso`), and every automorphism arises from a unique `u`.
Over a locally compact space, a path of invertible matrices gives a homotopy of automorphisms.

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
def trivialMatrixHom : Matrix (Fin n) (Fin m) C(X, 𝕜) ≃+
    (trivial 𝕜 X (.const X m) ⟶ trivial 𝕜 X (.const X n)) where
  toFun M :=
    { fiberMap x := (M.map (· x)).mulVecLin
      continuous_totalSpaceMap := continuous_mk_trivial_const_iff.2 ⟨continuous_proj _, by
        have h := (continuous_mk_trivial_const_iff (𝕜 := 𝕜) (X := X) (n := m)
          (b := fun p : TotalSpace Unit (trivial 𝕜 X (.const X m)).Fiber ↦ p.proj)
          (s := fun p ↦ p.snd)).1 continuous_id
        exact (continuous_matrix fun i j ↦ (M i j).continuous.comp h.1).matrix_mulVec h.2⟩ }
  invFun f := .of fun i j ↦
    ⟨fun x ↦ f.fiberMap x (Pi.single j 1 : Fin m → 𝕜) i,
      ((continuous_apply i).comp ((trivialConstHomAddEquiv m n f).continuous.clm_apply
        continuous_const)).congr fun x ↦ congrFun
          (LinearMap.congr_fun (coe_trivialConstHomAddEquiv_apply f x) (Pi.single j 1)) i⟩
  left_inv M := by
    ext i j x
    exact congrFun (Matrix.mulVec_single_one (M.map (· x)) j) i
  right_inv f := hom_ext fun x ↦ LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring <| funext fun i ↦
    congrFun (Matrix.mulVec_single_one
      (Matrix.of fun i j ↦ f.fiberMap x (Pi.single j 1 : Fin m → 𝕜) i) j) i
  map_add' M N := hom_ext fun x ↦ by
    rw [fiberMap_add]
    exact (congrArg _ (Matrix.map_add _ (fun _ _ ↦ rfl) M N)).trans (Matrix.mulVecLin_add _ _)

/-- The morphism of a matrix of functions acts on the fibre over `x` by the matrix of values at
`x`. -/
@[simp] theorem fiberMap_trivialMatrixHom (M : Matrix (Fin n) (Fin m) C(X, 𝕜)) (x : X) :
    (trivialMatrixHom M).fiberMap x = (M.map (· x)).mulVecLin := (rfl)

/-- The entries of the matrix of a morphism of trivial bundles are the coordinates of the images of
the standard basis vectors. -/
@[simp] theorem trivialMatrixHom_symm_apply
    (f : trivial 𝕜 X (.const X m) ⟶ trivial 𝕜 X (.const X n)) (i : Fin n) (j : Fin m) (x : X) :
    trivialMatrixHom.symm f i j x = f.fiberMap x (Pi.single j 1 : Fin m → 𝕜) i := (rfl)

/-- The morphism of the identity matrix is the identity. -/
@[simp] theorem trivialMatrixHom_one :
    trivialMatrixHom (1 : Matrix (Fin n) (Fin n) C(X, 𝕜)) = 𝟙 _ :=
  hom_ext fun x ↦ by
    rw [fiberMap_trivialMatrixHom, fiberMap_id, Matrix.map_one _ (by simp) (by simp)]
    exact Matrix.mulVecLin_one

/-- The morphism of a product of matrices is the composite of their morphisms. -/
theorem trivialMatrixHom_mul (M : Matrix (Fin n) (Fin m) C(X, 𝕜))
    (N : Matrix (Fin m) (Fin l) C(X, 𝕜)) :
    trivialMatrixHom (M * N) = trivialMatrixHom N ≫ trivialMatrixHom M :=
  hom_ext fun x ↦ by
    have h : (M * N).map (· x) = M.map (· x) * N.map (· x) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [fiberMap_comp, fiberMap_trivialMatrixHom, h]
    exact Matrix.mulVecLin_mul _ _

/-- The pullback along `f` of the morphism of a matrix of functions is the morphism of the matrix
of their composites with `f`. -/
@[simp] theorem pullbackMap_trivialMatrixHom (f : C(X, Y)) (M : Matrix (Fin n) (Fin m) C(Y, 𝕜)) :
    pullbackMap f (trivialMatrixHom M) = trivialMatrixHom (M.map (·.comp f)) :=
  hom_ext fun x ↦ (fiberMap_pullbackMap f _ x).trans <|
    (fiberMap_trivialMatrixHom M (f x)).trans (fiberMap_trivialMatrixHom (M.map (·.comp f)) x).symm

/-- The Kronecker product of two operators given by matrices is given by the Kronecker product of
the matrices. -/
private theorem kronecker_apply_eq_mulVec {f : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)}
    {g : (Fin p → 𝕜) →L[𝕜] (Fin q → 𝕜)} {M : Matrix (Fin n) (Fin m) 𝕜}
    {N : Matrix (Fin q) (Fin p) 𝕜} (hf : ∀ v, f v = M *ᵥ v) (hg : ∀ v, g v = N *ᵥ v)
    (v : Fin (m * p) → 𝕜) :
    f.kronecker g v = reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N) *ᵥ v := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [ContinuousLinearMap.kronecker_apply, hf, hg, mulVec, dotProduct, reindex_apply,
    submatrix_apply, Equiv.symm_apply_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    kronecker_apply, Finset.mul_sum, mul_assoc]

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
  refine (LinearMap.congr_fun (fiberMap_comp _ _ x) v).trans <|
    (hT _ _ x _).trans <| Eq.trans ?_ (LinearMap.congr_fun (fiberMap_comp _ _ x) v).symm
  refine ((Hom.fiberCLM_apply _ x v).symm.trans
    (DFunLike.congr_fun (fiberCLM_tensorHom _ _ x) v)).trans <|
      (kronecker_apply_eq_mulVec (f := (trivialMatrixHom M).fiberCLM x)
        (g := (trivialMatrixHom N).fiberCLM x) (M := M.map (· x)) (N := N.map (· x))
        (fun w ↦ (Hom.fiberCLM_apply _ x w).trans
          (LinearMap.congr_fun (fiberMap_trivialMatrixHom M x) w))
        (fun w ↦ (Hom.fiberCLM_apply _ x w).trans
          (LinearMap.congr_fun (fiberMap_trivialMatrixHom N x) w)) v).trans ?_
  exact congrArg ((reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)).map (· x) *ᵥ ·)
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
theorem trivialGLIso_mul (u v : GL (Fin n) C(X, 𝕜)) :
    trivialGLIso (u * v) = trivialGLIso v ≪≫ trivialGLIso u :=
  Iso.ext (by simp [trivialMatrixHom_mul])

/-- Every automorphism of a trivial bundle of constant rank is given by an invertible matrix of
continuous functions. -/
theorem trivialGLIso_surjective :
    Function.Surjective (trivialGLIso (𝕜 := 𝕜) (X := X) (n := n)) := fun e ↦
  ⟨⟨trivialMatrixHom.symm e.hom, trivialMatrixHom.symm e.inv,
    trivialMatrixHom.injective (by simp [trivialMatrixHom_mul]),
    trivialMatrixHom.injective (by simp [trivialMatrixHom_mul])⟩, Iso.ext (by simp)⟩

/-- An invertible matrix of continuous functions is determined by its automorphism. -/
theorem trivialGLIso_injective :
    Function.Injective (trivialGLIso (𝕜 := 𝕜) (X := X) (n := n)) := fun _ _ h ↦
  Units.ext (trivialMatrixHom.injective (congrArg Iso.hom h))

/-- **Paths of invertible matrices are homotopies of automorphisms.** Over a locally compact space,
the automorphisms of a trivial bundle given by two invertible matrices joined by a path of
invertible matrices are homotopic through isomorphisms. -/
theorem finiteRankAtlasHomotopic_trivialGLIso [LocallyCompactSpace X] {u v : GL (Fin n) C(X, 𝕜)}
    (h : Joined u v) : (trivialGLIso u).FiniteRankAtlasHomotopic (trivialGLIso v) := by
  obtain ⟨γ⟩ := h
  -- The entries of `γ` and of its inverse are continuous functions on `X × [0, 1]`.
  let F (w : C(unitInterval, Matrix (Fin n) (Fin n) C(X, 𝕜))) :
      Matrix (Fin n) (Fin n) C(X × unitInterval, 𝕜) := .of fun i j ↦
    ⟨fun p ↦ w p.2 i j p.1, by fun_prop⟩
  have hF (w w' : C(unitInterval, Matrix (Fin n) (Fin n) C(X, 𝕜))) (h : ∀ t, w t * w' t = 1) :
      F w * F w' = 1 := by
    ext i j p
    have := congr($(h p.2) i j p.1)
    simp only [Matrix.mul_apply, Matrix.one_apply, FunLike.coe_sum, Finset.sum_apply] at this
    simp only [F, Matrix.mul_apply, Matrix.one_apply, FunLike.coe_sum, Finset.sum_apply]
    split_ifs at this ⊢ <;> exact this
  let W : GL (Fin n) C(X × unitInterval, 𝕜) :=
    ⟨F ⟨fun t ↦ γ t, Units.continuous_val.comp γ.continuous⟩,
      F ⟨fun t ↦ ↑(γ t)⁻¹, Units.continuous_coe_inv.comp γ.continuous⟩,
      hF _ _ fun t ↦ (γ t).mul_inv, hF _ _ fun t ↦ (γ t).inv_mul⟩
  -- By the definition of `F`, the value of `W` at `(x, t)` is the value of `γ t` at `x`.
  have hW (x : X) (t : unitInterval) :
      W.val.map (· (x, t)) = (γ t).val.map (· x) := rfl
  refine ⟨trivialGLIso W, fun x ↦ ⟨?_, ?_⟩⟩
  · exact congrArg Matrix.mulVecLin ((hW x 0).trans (by rw [γ.source]))
  · exact congrArg Matrix.mulVecLin ((hW x 1).trans (by rw [γ.target]))

end TauCeti.FiniteRankAtlas
