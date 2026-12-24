/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Span.Pi
public import TauCeti.RingTheory.Grassmannian.Chart.Basic
import TauCeti.RingTheory.Grassmannian.Chart.Locus

/-!
# Points of the Grassmannian given by a matrix of coordinates

Let `A` be an algebra over the commutative ring `R` and let `ι` be a finite type. A family
`U : ι → Fin k → A` of vectors that spans `A^k`, the columns of a matrix with `k` rows, defines a
surjection `A ⊗[R] R^ι → A^k` and hence a point `Module.Grassmannian.ofColumns` of
`G(k, A ⊗[R] R^ι; A)`. For `k = 1` these are homogeneous coordinates of a point of a projective
space. Over a local ring every point has such coordinates, base change applies the ring map to the
coordinates, and a linear map `α` carries one point into another exactly when the coordinates of the
second, composed with `α`, are the images of those of the first under a matrix. In
particular, the coordinates of a point are unique up to an invertible matrix.

## Main definitions

* `Module.Grassmannian.columnMap R U`: the linear map `A ⊗[R] R^ι → A^k` with columns `U`.
* `Module.Grassmannian.ofColumns R U hU`: its kernel, as a point of the Grassmannian.

## Main results

* `Module.Grassmannian.map_ofColumns`: base change of a point given by columns.
* `Module.Grassmannian.exists_ofColumns_eq`: over a local ring, every point is given by columns.
* `Module.Grassmannian.map_toSubmodule_ofColumns_le_iff`: a linear map `α` carries the point with
  columns `V` into the point with columns `U` exactly when `U ∘ α = c V` for a matrix `c`.
* `Module.Grassmannian.ofColumns_eq_ofColumns_iff`: two families of columns give the same point
  exactly when they differ by an invertible matrix.
-/

public section

universe u w

open Module TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {A B : Type w} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}

variable (R) in
/-- The `A`-linear map `A ⊗[R] R^ι → A^k` with columns `U`, sending `b ⊗ x` to
`b • ∑ i, x i • U i`. -/
noncomputable def columnMap (U : ι → Fin k → A) : A ⊗[R] (ι → R) →ₗ[A] Fin k → A :=
  (Fintype.linearCombination R U).liftBaseChange A

/-- The value of the linear map with columns `U` on a pure tensor. -/
@[simp]
theorem columnMap_tmul (U : ι → Fin k → A) (b : A) (x : ι → R) :
    columnMap R U (b ⊗ₜ x) = b • ∑ i, x i • U i := by
  simp [columnMap, Fintype.linearCombination_apply]

/-- The linear map with columns `U` takes the values `U` on the standard basis. -/
@[simp high]
theorem columnMap_tmul_single [DecidableEq ι] (U : ι → Fin k → A) (b : A) (i : ι) :
    columnMap R U (b ⊗ₜ Pi.single i 1) = b • U i := by
  simp [Pi.single_apply, ite_smul]

/-- Every linear map `A ⊗[R] R^ι → A^k` is given by its values on the standard basis. -/
theorem columnMap_fun_apply_tmul_single [DecidableEq ι] (φ : A ⊗[R] (ι → R) →ₗ[A] Fin k → A) :
    columnMap R (fun i ↦ φ (1 ⊗ₜ Pi.single i 1)) = φ :=
  ((Pi.basisFun R ι).baseChange A).ext fun i ↦ by
    rw [Basis.baseChange_apply, Pi.basisFun_apply, columnMap_tmul_single, one_smul]

/-- The linear map with given columns is natural in the algebra. -/
theorem columnMap_rTensor (f : A →ₐ[R] B) (U : ι → Fin k → A) (x : A ⊗[R] (ι → R)) :
    columnMap R (fun i ↦ f ∘ U i) (f.toLinearMap.rTensor (ι → R) x) = f ∘ columnMap R U x := by
  induction x using TensorProduct.inductionOn with
  | tmul b x => ext; simp
  | add x y hx hy => ext; simp [hx, hy]

/-- The range of the linear map with columns `U` is the span of the columns. -/
@[simp]
theorem range_columnMap (U : ι → Fin k → A) :
    LinearMap.range (columnMap R U) = Submodule.span A (Set.range U) := by
  rw [columnMap, LinearMap.range_liftBaseChange, Fintype.range_linearCombination,
    Submodule.span_span_of_tower]

/-- The linear map with columns `U` is surjective if and only if the columns span `A^k`. -/
theorem columnMap_surjective_iff {U : ι → Fin k → A} :
    Function.Surjective (columnMap R U) ↔ Submodule.span A (Set.range U) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_columnMap]

variable (R) in
/-- The point of `G(k, A ⊗[R] R^ι; A)` given by a matrix whose columns `U` span `A^k`: the kernel
of the linear map with columns `U`. -/
noncomputable def ofColumns (U : ι → Fin k → A) (hU : Submodule.span A (Set.range U) = ⊤) :
    G(k, A ⊗[R] (ι → R); A) :=
  ofSurjective (columnMap R U) (columnMap_surjective_iff.2 hU) (rankAtStalk_fin_fun k)

/-- The point with columns `U` is the kernel of the linear map with columns `U`. -/
@[simp]
theorem toSubmodule_ofColumns (U : ι → Fin k → A) (hU : Submodule.span A (Set.range U) = ⊤) :
    (ofColumns R U hU).toSubmodule = LinearMap.ker (columnMap R U) :=
  toSubmodule_ofSurjective _ _ _

/-- Base change of a point given by columns applies the algebra map to the coordinates. -/
@[simp]
theorem map_ofColumns (f : A →ₐ[R] B) (U : ι → Fin k → A)
    (hU : Submodule.span A (Set.range U) = ⊤) :
    map f (ofColumns R U hU) =
      ofColumns R (fun i ↦ f ∘ U i) (Submodule.span_range_ringHom_comp_eq_top f hU) := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le, toSubmodule_ofColumns, toSubmodule_ofColumns]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, columnMap_rTensor, LinearMap.mem_ker.1 hx]
  ext
  simp

/-- Over a local ring, every point of the Grassmannian of a finite free module is given by the
columns of a matrix. -/
theorem exists_ofColumns_eq [IsLocalRing A] (N : G(k, A ⊗[R] (ι → R); A)) :
    ∃ (U : ι → Fin k → A) (hU : Submodule.span A (Set.range U) = ⊤), ofColumns R U hU = N := by
  classical
  obtain ⟨y, hy⟩ := N.exists_mem_chart_of_isLocalRing ((Pi.basisFun R ι).baseChange A) (by
    rw [Basis.span_eq, sup_top_eq])
  -- the linear map of the chart is surjective, as it takes the standard basis as values
  let φ : A ⊗[R] (ι → R) →ₗ[A] Fin k → A := (chartEquiv A _ ⟨N, hy⟩).val
  have hφ : columnMap R (fun i ↦ φ (1 ⊗ₜ Pi.single i 1)) = φ := columnMap_fun_apply_tmul_single φ
  refine ⟨fun i ↦ φ (1 ⊗ₜ Pi.single i 1), columnMap_surjective_iff (R := R).1 ?_, ?_⟩
  · rw [hφ]
    exact (TauCeti.leftInverse_fintypeLinearCombination
      (chartEquiv A _ ⟨N, hy⟩).property).surjective
  · ext : 1
    rw [toSubmodule_ofColumns, hφ]
    exact ker_chartEquiv_apply _ ⟨N, hy⟩

/-- A linear map `α` carries the point with columns `V` into the point with columns `U` exactly when
the columns of `U ∘ α` are the images of the columns of `V` under a matrix `c`. The two points
may have different quotient ranks `k` and `l`, and `c` has `k` rows and `l` columns. -/
theorem map_toSubmodule_ofColumns_le_iff [DecidableEq κ] {l : ℕ}
    (α : A ⊗[R] (κ → R) →ₗ[A] A ⊗[R] (ι → R)) {U : ι → Fin k → A} {V : κ → Fin l → A}
    (hU : Submodule.span A (Set.range U) = ⊤) (hV : Submodule.span A (Set.range V) = ⊤) :
    (ofColumns R V hV).toSubmodule.map α ≤ (ofColumns R U hU).toSubmodule ↔
      ∃ c : Matrix (Fin k) (Fin l) A, ∀ i,
        columnMap R U (α (1 ⊗ₜ Pi.single i 1)) = c.mulVec (V i) := by
  have hV' := (columnMap_surjective_iff (R := R)).2 hV
  rw [toSubmodule_ofColumns, toSubmodule_ofColumns, Submodule.map_le_iff_le_comap,
    ← LinearMap.ker_comp]
  refine ⟨fun H ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · -- `U ∘ α` factors through the quotient by the kernel of `V`, which is `A^l`
    let g : (Fin l → A) →ₗ[A] Fin k → A :=
      (LinearMap.ker (columnMap R V)).liftQ (columnMap R U ∘ₗ α) H ∘ₗ
        ((columnMap R V).quotKerEquivOfSurjective hV').symm.toLinearMap
    refine ⟨LinearMap.toMatrix' g, fun i ↦ ?_⟩
    have h : ((columnMap R V).quotKerEquivOfSurjective hV').symm (V i) =
        (LinearMap.ker (columnMap R V)).mkQ (1 ⊗ₜ Pi.single i 1) := by
      rw [LinearEquiv.symm_apply_eq]
      simp
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
      Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
  · have : columnMap R U ∘ₗ α = c.mulVecLin ∘ₗ columnMap R V :=
      ((Pi.basisFun R κ).baseChange A).ext fun i ↦ by
        rw [Basis.baseChange_apply, Pi.basisFun_apply, LinearMap.comp_apply, hc,
          LinearMap.comp_apply, columnMap_tmul_single, one_smul, Matrix.mulVecLin_apply]
    rw [this]
    exact LinearMap.ker_le_ker_comp _ _

/-- **Coordinates are unique up to an invertible matrix.** Two families of columns give the same
point exactly when an invertible matrix carries one to the other. -/
theorem ofColumns_eq_ofColumns_iff {U V : ι → Fin k → A}
    {hU : Submodule.span A (Set.range U) = ⊤} {hV : Submodule.span A (Set.range V) = ⊤} :
    ofColumns R U hU = ofColumns R V hV ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin k) A, ∀ i, g.val.mulVec (U i) = V i := by
  classical
  have key : (ofColumns R U hU).toSubmodule ≤ (ofColumns R V hV).toSubmodule ↔
      ∃ c : Matrix (Fin k) (Fin k) A, ∀ i, V i = c.mulVec (U i) := by
    simpa using map_toSubmodule_ofColumns_le_iff (R := R) .id hV hU
  refine ⟨fun H ↦ ?_, fun ⟨g, hg⟩ ↦ eq_of_le (key.2 ⟨g, fun i ↦ (hg i).symm⟩)⟩
  obtain ⟨c, hc⟩ := key.1 (H ▸ le_rfl)
  have hsurj : Function.Surjective c.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.range_eq_top, ← top_le_iff, ← hV, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨U i, (hc i).symm⟩
  exact ⟨(Matrix.mulVec_surjective_iff_isUnit.1 hsurj).unit, fun i ↦ (hc i).symm⟩

end Module.Grassmannian
