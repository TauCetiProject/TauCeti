/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# Currying continuous alternating maps without domain norms

This file provides the pointwise interior product for continuous alternating maps on topological
modules. Fixing a vector gives a linear operator on forms over any semiring acting continuously
on the codomain and commuting with the base scalars. If the base scalars act continuously
and commute with each other on the codomain, the interior product is also linear in the
inserted vector. This includes the case of a commutative base semiring.

## Main declarations

* `ContinuousAlternatingMap.map_insertNth'`: the alternating insertion-sign formula.
* `ContinuousAlternatingMap.curryLeftTopological`: the norm-free interior product.
* `ContinuousAlternatingMap.curryLeftTopologicalLinear`: the interior product with a fixed
  vector, as a linear map of alternating maps over any scalars acting on the codomain.
* `ContinuousAlternatingMap.curryLeftTopological_curryLeftTopological`: inserting the same vector
  twice gives zero.

The construction of `curryLeftTopologicalLinear` follows Mathlib's `AlternatingMap.curryLeft`,
including its proof that the resulting map is alternating. Over a commutative semiring,
forgetting continuity in `curryLeftTopological` recovers `AlternatingMap.curryLeft`.
The sign formula follows from `AlternatingMap.map_insertNth_of_semiring`.

## References

* Yury Kudryashov's `DeRhamCohomology` project, whose alternating-map design informs the
  surrounding differential-form API.
-/

public section

namespace ContinuousAlternatingMap

section MapInsert

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Inserting a vector into a continuous alternating map gives the usual alternating sign. -/
theorem map_insertNth' {n : ℕ} (f : M [⋀^Fin (n + 1)]→L[R] N) (p : Fin (n + 1))
    (x : M) (v : Fin n → M) :
    f (p.insertNth x v) = (-1 : ℤ) ^ (p : ℕ) • f (Matrix.vecCons x v) :=
  f.toAlternatingMap.map_insertNth_of_semiring p x v

end MapInsert

section CurryLinear

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]
  (S : Type*) [Semiring S] [Module S N] [ContinuousConstSMul S N] [SMulCommClass R S N]

/-- The interior product with a fixed vector `x`, as a linear map of alternating maps over any
scalars acting on the codomain. -/
def curryLeftTopologicalLinear {n : ℕ} (x : M) :
    (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N where
  toFun f :=
    { toMultilinearMap := MultilinearMap.mk' (fun v ↦ f (Matrix.vecCons x v))
        (fun v i a b ↦ by simp only [Matrix.vecCons, Fin.cons_update, f.map_update_add])
        (fun v i c a ↦ by
          simp only [Matrix.vecCons, Fin.cons_update, f.map_update_smul, RingHom.id_apply])
      cont := f.cont.comp (continuous_const.matrixVecCons continuous_id)
      map_eq_zero_of_eq' v i j hv hij :=
        f.map_eq_zero_of_eq _ (by simpa) ((Fin.succ_injective _).ne hij) }
  map_add' _ _ := by
    ext v
    rfl
  map_smul' _ _ := by
    ext v
    rfl

@[simp]
theorem curryLeftTopologicalLinear_apply_apply {n : ℕ} (x : M)
    (f : M [⋀^Fin (n + 1)]→L[R] N) (v : Fin n → M) :
    curryLeftTopologicalLinear S x f v = f (Matrix.vecCons x v) :=
  (rfl)

/-- The interior product with the zero vector vanishes. -/
@[simp]
theorem curryLeftTopologicalLinear_zero {n : ℕ} :
    (curryLeftTopologicalLinear S (0 : M) :
        (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N) = 0 := by
  ext f v
  simpa only [curryLeftTopologicalLinear_apply_apply, LinearMap.zero_apply, zero_apply] using
    f.map_coord_zero (m := Matrix.vecCons 0 v) 0 rfl

/-- The interior product is additive in the inserted vector. -/
@[simp]
theorem curryLeftTopologicalLinear_add {n : ℕ} (x y : M) :
    (curryLeftTopologicalLinear S (x + y) :
        (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N) =
      curryLeftTopologicalLinear S x + curryLeftTopologicalLinear S y := by
  ext f v
  simp only [curryLeftTopologicalLinear_apply_apply, LinearMap.add_apply, add_apply, vecCons_add]

/-- Inserting the same vector twice gives zero. -/
@[simp]
theorem curryLeftTopologicalLinear_curryLeftTopologicalLinear {n : ℕ} (x : M)
    (f : M [⋀^Fin (n + 2)]→L[R] N) :
    curryLeftTopologicalLinear S x (curryLeftTopologicalLinear S x f) = 0 := by
  ext v
  simp only [curryLeftTopologicalLinear_apply_apply, zero_apply]
  exact f.map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one

end CurryLinear

section CurryLinearRing

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  (S : Type*) [Semiring S] [Module S N] [ContinuousConstSMul S N] [SMulCommClass R S N]

/-- The interior product with `-x` is the negative of the interior product with `x`. -/
@[simp]
theorem curryLeftTopologicalLinear_neg {n : ℕ} (x : M) :
    (curryLeftTopologicalLinear S (-x) :
        (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N) =
      -curryLeftTopologicalLinear S x := by
  rw [eq_neg_iff_add_eq_zero, ← curryLeftTopologicalLinear_add, neg_add_cancel,
    curryLeftTopologicalLinear_zero]

/-- The interior product with `x - y` is the difference of the interior products. -/
@[simp]
theorem curryLeftTopologicalLinear_sub {n : ℕ} (x y : M) :
    (curryLeftTopologicalLinear S (x - y) :
        (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N) =
      curryLeftTopologicalLinear S x - curryLeftTopologicalLinear S y := by
  rw [sub_eq_add_neg, curryLeftTopologicalLinear_add, curryLeftTopologicalLinear_neg,
    sub_eq_add_neg]

end CurryLinearRing

section Curry

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousConstSMul R N] [SMulCommClass R R N]

attribute [local instance] SMulCommClass.symm in
/-- The interior product is homogeneous in the inserted vector. -/
@[simp]
theorem curryLeftTopologicalLinear_smul
    (S : Type*) [Semiring S] [Module S N] [ContinuousConstSMul S N]
    [SMulCommClass R S N]
    {n : ℕ} (r : R) (x : M) :
    (curryLeftTopologicalLinear S (r • x) :
        (M [⋀^Fin (n + 1)]→L[R] N) →ₗ[S] M [⋀^Fin n]→L[R] N) =
      r • curryLeftTopologicalLinear S x := by
  ext f v
  simp only [curryLeftTopologicalLinear_apply_apply, LinearMap.smul_apply, smul_apply,
    vecCons_smul]

/-- The pointwise interior product obtained by fixing the first vector argument.

This is the norm-free companion to Mathlib's normed `ContinuousAlternatingMap.curryLeft`: it is
linear in the inserted vector because it is bundled as a linear map, while continuity is required
only in the remaining alternating arguments. -/
def curryLeftTopological {n : ℕ}
    (f : M [⋀^Fin (n + 1)]→L[R] N) : M →ₗ[R] M [⋀^Fin n]→L[R] N where
  toFun x := curryLeftTopologicalLinear R x f
  map_add' x y := LinearMap.congr_fun (curryLeftTopologicalLinear_add R x y) f
  map_smul' c x := LinearMap.congr_fun (curryLeftTopologicalLinear_smul R c x) f

@[simp]
theorem curryLeftTopological_apply_apply {n : ℕ} (f : M [⋀^Fin (n + 1)]→L[R] N) (x : M)
    (v : Fin n → M) : curryLeftTopological f x v = f (Matrix.vecCons x v) :=
  (rfl)

@[simp]
theorem curryLeftTopologicalLinear_apply
    (S : Type*) [Semiring S] [Module S N] [ContinuousConstSMul S N] [SMulCommClass R S N]
    {n : ℕ} (x : M) (f : M [⋀^Fin (n + 1)]→L[R] N) :
    curryLeftTopologicalLinear S x f = curryLeftTopological f x := by
  ext v
  simp only [curryLeftTopologicalLinear_apply_apply, curryLeftTopological_apply_apply]

@[simp]
theorem curryLeftTopological_zero {n : ℕ} :
    curryLeftTopological (0 : M [⋀^Fin (n + 1)]→L[R] N) = 0 := by
  ext x v
  simp

@[simp]
theorem curryLeftTopological_add {n : ℕ} (f g : M [⋀^Fin (n + 1)]→L[R] N) :
    curryLeftTopological (f + g) = curryLeftTopological f + curryLeftTopological g := by
  ext x v
  simp

@[simp]
theorem curryLeftTopological_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [ContinuousConstSMul S N] [SMulCommClass R S N] {n : ℕ} (c : S)
    (f : M [⋀^Fin (n + 1)]→L[R] N) :
    curryLeftTopological (c • f) = c • curryLeftTopological f := by
  ext x v
  simp

/-- Inserting the same vector twice into an alternating map gives zero. -/
@[simp]
theorem curryLeftTopological_curryLeftTopological {n : ℕ}
    (f : M [⋀^Fin (n + 2)]→L[R] N) (x : M) :
    curryLeftTopological (curryLeftTopological f x) x = 0 :=
  curryLeftTopologicalLinear_curryLeftTopologicalLinear R x f

end Curry

section CurryRing

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul R N] [SMulCommClass R R N]

@[simp]
theorem curryLeftTopological_neg {n : ℕ} (f : M [⋀^Fin (n + 1)]→L[R] N) :
    curryLeftTopological (-f) = -curryLeftTopological f := by
  ext x v
  simp

@[simp]
theorem curryLeftTopological_sub {n : ℕ} (f g : M [⋀^Fin (n + 1)]→L[R] N) :
    curryLeftTopological (f - g) = curryLeftTopological f - curryLeftTopological g := by
  ext x v
  simp

end CurryRing

section Comparison

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousConstSMul R N]

@[simp]
theorem toAlternatingMap_curryLeftTopological {n : ℕ} (f : M [⋀^Fin (n + 1)]→L[R] N) (x : M) :
    (curryLeftTopological f x).toAlternatingMap = f.toAlternatingMap.curryLeft x := by
  ext v
  simp

end Comparison

end ContinuousAlternatingMap
