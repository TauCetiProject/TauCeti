/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Currying continuous multilinear maps in a finite-dimensional first variable

Separating the first variable of a multilinear map in `n + 1` variables gives a linear map into the
multilinear maps in the other `n` variables (Mathlib's `multilinearCurryLeftEquiv`). For continuous
multilinear maps between normed spaces this is Mathlib's `continuousMultilinearCurryLeftEquiv`,
whose construction uses bounds. When the first space is a finite-dimensional Hausdorff topological
vector space over a complete nontrivially normed field, no norms are needed:
`ContinuousMultilinearMap.curryLeftEquivOfFiniteDimensional`. Fixing the first variable of a
continuous multilinear map leaves a continuous map, a linear map out of the first space is
continuous (`LinearMap.continuous_of_finiteDimensional`), and expanding the first variable in a
basis writes an uncurried map as a finite sum of continuous maps. The other spaces can be arbitrary
topological modules. This applies to the fibres of vector bundles, such as tangent spaces, which
carry a topology but no norm.

## Main definitions

* `ContinuousMultilinearMap.curryLeftEquivOfFiniteDimensional`: the linear equivalence between
  continuous multilinear maps in `n + 1` variables and continuous linear maps into the continuous
  multilinear maps in the last `n` variables, for a finite-dimensional first variable.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} {n : ℕ} {M : Fin (n + 1) → Type*} {N : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [IsTopologicalAddGroup (M 0)] [ContinuousSMul 𝕜 (M 0)] [T2Space (M 0)]
  [FiniteDimensional 𝕜 (M 0)] [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul 𝕜 N]

variable (𝕜 M N) in
/-- **Separating the first variable.** When the first space `M 0` is a finite-dimensional Hausdorff
topological vector space, a continuous multilinear map `f` in `n + 1` variables is the same as a
continuous linear map `θ` into the continuous multilinear maps in the last `n` variables, by
`f (u₀, u₁, …, uₙ) = θ u₀ (u₁, …, uₙ)`. For normed spaces this is the linear equivalence underlying
Mathlib's `continuousMultilinearCurryLeftEquiv`. -/
def curryLeftEquivOfFiniteDimensional :
    ContinuousMultilinearMap 𝕜 M N ≃ₗ[𝕜]
      (M 0 →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ M i.succ) N) where
  -- The equations below hold for the underlying multilinear maps, by Mathlib's algebraic currying.
  toFun f := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨f.toMultilinearMap.curryLeft u,
        f.cont.comp (continuous_const.finCons continuous_id)⟩
      map_add' := fun u v ↦ toMultilinearMap_injective (f.toMultilinearMap.curryLeft.map_add u v)
      map_smul' := fun c u ↦
        toMultilinearMap_injective (f.toMultilinearMap.curryLeft.map_smul c u) }
  invFun θ := ⟨LinearMap.uncurryLeft (toMultilinearMapLinear ∘ₗ θ.toLinearMap), by
    -- Expanding the first variable in a basis `b` of `M 0` writes the map as a finite sum of
    -- continuous functions.
    let b := Module.finBasis 𝕜 (M 0)
    have h (u : ∀ i, M i) : LinearMap.uncurryLeft (toMultilinearMapLinear ∘ₗ θ.toLinearMap) u =
        ∑ k, b.repr (u 0) k • θ (b k) (Fin.tail u) := by
      rw [LinearMap.uncurryLeft_apply, LinearMap.comp_apply, toMultilinearMapLinear_apply,
        ContinuousLinearMap.coe_coe, coe_coe]
      conv_lhs => rw [← b.sum_repr (u 0)]
      simp only [_root_.map_sum, _root_.map_smul, sum_apply, smul_apply]
    refine (continuous_finsetSum _ fun k _ ↦ ?_).congr fun u ↦ (h u).symm
    exact ((b.coord k).continuous_of_finiteDimensional.comp (continuous_apply 0)).smul
      ((θ (b k)).cont.comp (continuous_pi fun i ↦ continuous_apply i.succ))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := toMultilinearMap_injective f.toMultilinearMap.uncurry_curryLeft
  right_inv θ := by
    ext u v
    -- Both constructions evaluate as the underlying algebraic currying and uncurrying.
    change θ (Fin.cons (α := M) u v 0) (Fin.tail (Fin.cons (α := M) u v)) = θ u v
    rw [Fin.cons_zero, Fin.tail_cons]

@[simp]
theorem curryLeftEquivOfFiniteDimensional_apply_apply (f : ContinuousMultilinearMap 𝕜 M N)
    (u : M 0) (v : ∀ i : Fin n, M i.succ) :
    curryLeftEquivOfFiniteDimensional 𝕜 M N f u v = f (Fin.cons u v) :=
  (rfl)

@[simp]
theorem curryLeftEquivOfFiniteDimensional_symm_apply
    (θ : M 0 →L[𝕜] ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ M i.succ) N) (u : ∀ i, M i) :
    (curryLeftEquivOfFiniteDimensional 𝕜 M N).symm θ u = θ (u 0) (Fin.tail u) :=
  (rfl)

end ContinuousMultilinearMap
