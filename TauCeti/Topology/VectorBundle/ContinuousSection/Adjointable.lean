/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.ContinuousSection.CStarModule
public import TauCeti.Topology.VectorBundle.Riemannian.Adjoint
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.DenseRange
import TauCeti.Topology.VectorBundle.BundleMap.Hom
import TauCeti.Topology.VectorBundle.ContinuousSection.Span
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Adjointable maps between continuous sections are bundle maps

Let `E` and `E'` be Hermitian vector bundles of finite rank over a compact space `B`, and give
their continuous sections the Hilbert C⋆-module structure over `C(B, ℂ)` with the fibrewise inner
product. A bundle map `A x : E x →L[ℂ] E' x` which is continuous in charts acts on continuous
sections, and this action is adjointable: its adjoint is the action of the fibrewise adjoints.

If `B` is moreover completely regular, for instance a compact Hausdorff space, every adjointable map
`T` arises in this way from a unique bundle map.
Paschke's inequality `⟪T s, T s⟫ ≤ ‖T‖ ^ 2 • ⟪s, s⟫`, read at a point `x`, says that
`‖T s x‖ ≤ ‖T‖ * ‖s x‖`. So `T s x` depends only on the vector `s x`, and since every vector of
`E x` is the value of a continuous section this defines the map `T.fiberMap x : E x →L[ℂ] E' x`.
The operator norm of `T` is the supremum of the operator norms of its fibre maps. Under this
correspondence the module unitaries are the continuous families of linear isometric isomorphisms.

Since the polar decomposition of an invertible adjointable map has a unitary part, two Hermitian
bundles which are isomorphic as vector bundles are isometrically isomorphic. In particular the
Hilbert module of continuous sections of a vector bundle does not depend on the choice of a
Hermitian metric, up to unitary isomorphism.

## Main definitions

* `TauCeti.IsContinuousBundleMap.adjointableMap`: the adjointable map `s ↦ (x ↦ A x (s x))`.
* `TauCeti.AdjointableMap.fiberMap`: the map induced by an adjointable map on a fibre.
* `TauCeti.ContinuousSection.homEquivAdjointableMap`: the continuous sections of the bundle
  `Hom(E, E')` are the adjointable maps between the continuous sections of `E` and `E'`.
* `TauCeti.IsContinuousBundleMap.cstarModuleUnitary` and
  `TauCeti.CStarModuleUnitary.fiberLinearIsometryEquiv`: the module unitary of an isometric
  isomorphism of bundles, and the isometric isomorphism of bundles given by a module unitary.

## Main results

* `TauCeti.AdjointableMap.norm_le_iff_forall_norm_fiberMap_le`: the norm of an adjointable map is
  computed on the fibres.
* `TauCeti.IsContinuousBundleMap.exists_linearIsometryEquiv`: isomorphic Hermitian bundles are
  isometrically isomorphic.
* `TauCeti.ContinuousSection.nonempty_cstarModuleUnitary_iff`: the Hilbert modules of continuous
  sections of two Hermitian bundles are unitarily isomorphic if and only if the bundles are
  isomorphic.

## References

* Richard G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962).
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapters 1 and 3.
-/

public section

noncomputable section

open Bundle
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {B F F' F'' : Type*} [TopologicalSpace B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℂ F E] [ContinuousFiberNorm F E]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E']
  [VectorBundle ℂ F' E'] [ContinuousFiberNorm F' E']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] {E'' : B → Type*}
  [TopologicalSpace (TotalSpace F'' E'')] [∀ x, NormedAddCommGroup (E'' x)]
  [∀ x, InnerProductSpace ℂ (E'' x)] [FiberBundle F'' E''] [VectorBundle ℂ F'' E'']
  [ContinuousFiberNorm F'' E'']

/-! ### The adjointable map of a bundle map -/

namespace IsContinuousBundleMap

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']

/-- **The adjointable map of a bundle map.** A bundle map `A x : E x →L[ℂ] E' x` between Hermitian
vector bundles of finite rank over a compact base, continuous in charts, acts on continuous sections
by `s ↦ (x ↦ A x (s x))`. The adjoint is the action of the fibrewise adjoints
(`TauCeti.IsContinuousBundleMap.adjoint_adjointableMap`). -/
def adjointableMap {A : ∀ x, E x →L[ℂ] E' x} (hA : IsContinuousBundleMap ℂ F F' id A) :
    AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E') :=
  have := FiniteDimensional.completeSpace ℂ F
  have := FiniteDimensional.completeSpace ℂ F'
  have (x : B) : CompleteSpace (E x) := VectorBundle.completeSpace ℂ F E x
  have (x : B) : CompleteSpace (E' x) := VectorBundle.completeSpace ℂ F' E' x
  .ofAdjointPair
    (ContinuousSection.compBundleMap (ψ := id) A fun _ ↦ hA.continuous_section continuous_id)
    (ContinuousSection.compBundleMap (ψ := id) (fun x ↦ ContinuousLinearMap.adjoint (A x))
      fun _ ↦ hA.adjoint.continuous_section continuous_id)
    fun s t ↦ ContinuousMap.ext fun x ↦ by simp [ContinuousLinearMap.adjoint_inner_right]

@[simp]
theorem adjointableMap_apply_apply {A : ∀ x, E x →L[ℂ] E' x}
    (hA : IsContinuousBundleMap ℂ F F' id A) (s : ContinuousSection ℂ F E) (x : B) :
    hA.adjointableMap s x = A x (s x) := by
  simp [adjointableMap]

/-- The adjoint of the action of a bundle map is the action of the fibrewise adjoints. -/
@[simp]
theorem adjoint_adjointableMap [∀ x, CompleteSpace (E x)] [∀ x, CompleteSpace (E' x)]
    {A : ∀ x, E x →L[ℂ] E' x} (hA : IsContinuousBundleMap ℂ F F' id A) :
    hA.adjointableMap.adjoint = hA.adjoint.adjointableMap :=
  AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by
    rw [adjointableMap_apply_apply]
    simp [adjointableMap]

/-- The identity bundle map acts as the identity. -/
@[simp]
theorem adjointableMap_id :
    (isContinuousBundleMap_id (𝕜 := ℂ) (F := F) (E := E)).adjointableMap = .id _ _ :=
  AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by simp

/-- The action of bundle maps on continuous sections is compatible with composition. -/
theorem adjointableMap_comp_adjointableMap [FiniteDimensional ℂ F''] {A : ∀ x, E x →L[ℂ] E' x}
    {A' : ∀ x, E' x →L[ℂ] E'' x} (hA' : IsContinuousBundleMap ℂ F' F'' id A')
    (hA : IsContinuousBundleMap ℂ F F' id A) :
    hA'.adjointableMap.comp hA.adjointableMap =
      (hA.comp continuous_id hA').adjointableMap :=
  AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by simp

end IsContinuousBundleMap

/-! ### The fibre maps of an adjointable map -/

namespace AdjointableMap

/-- **Paschke's inequality at a point.** An adjointable map `T` between the Hilbert modules of
continuous sections satisfies `‖T s x‖ ≤ ‖T‖ * ‖s x‖` at every point `x`. -/
theorem norm_apply_apply_le
    (T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E'))
    (s : ContinuousSection ℂ F E) (x : B) : ‖T s x‖ ≤ ‖T‖ * ‖s x‖ := by
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (ContinuousMap.le_def.1 (T.inner_map_map_le_norm_sq_smul s) x)
    (ContinuousMap.le_def.1 (CStarModule.inner_self_nonneg (A := C(B, ℂ)) (x := T s)) x)
  rw [smul_apply, norm_smul, ContinuousSection.norm_inner_self_apply,
    ContinuousSection.norm_inner_self_apply, Real.norm_of_nonneg (by positivity), ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- The value of `T s` at `x` depends only on the value of `s` at `x`. -/
theorem apply_apply_congr
    (T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E'))
    {s t : ContinuousSection ℂ F E} {x : B} (h : s x = t x) : T s x = T t x :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| by
    simpa [ContinuousSection.sub_apply, h] using T.norm_apply_apply_le (s - t) x

variable [CompletelyRegularSpace B]
  (T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E'))

/-- **The fibre map of an adjointable map.** An adjointable map `T` between the Hilbert modules of
continuous sections of two Hermitian vector bundles over a compact completely regular base, for
instance a compact Hausdorff space, induces on the fibres over `x` the continuous linear map sending
`s x` to `T s x`. -/
def fiberMap (x : B) : E x →L[ℂ] E' x :=
  have hs (v : E x) := (ContinuousSection.exists_apply_eq (F := F) ℂ v).choose_spec
  LinearMap.mkContinuous
    { toFun v := T (ContinuousSection.exists_apply_eq (F := F) ℂ v).choose x
      map_add' v w := by
        rw [← ContinuousSection.add_apply, ← map_add]
        exact T.apply_apply_congr (by simp [hs])
      map_smul' c v := by
        rw [RingHom.id_apply, ← ContinuousSection.smul_apply, ← map_smul]
        exact T.apply_apply_congr (by simp [hs]) } ‖T‖
    fun v ↦ (T.norm_apply_apply_le _ x).trans_eq (by rw [hs])

@[simp]
theorem fiberMap_apply (s : ContinuousSection ℂ F E) (x : B) : T.fiberMap x (s x) = T s x :=
  T.apply_apply_congr (ContinuousSection.exists_apply_eq (F := F) ℂ (s x)).choose_spec

/-- The fibre map of `T` over `x` is the only map which sends `s x` to `T s x`. -/
theorem fiberMap_eq_iff {x : B} {A : E x →L[ℂ] E' x} :
    T.fiberMap x = A ↔ ∀ s : ContinuousSection ℂ F E, A (s x) = T s x := by
  refine ⟨fun h s ↦ by rw [← h, fiberMap_apply], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
  rw [fiberMap_apply, h]

theorem norm_fiberMap_le (x : B) : ‖T.fiberMap x‖ ≤ ‖T‖ :=
  (T.fiberMap x).opNorm_le_bound (norm_nonneg T) fun v ↦ by
    obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
    simpa using T.norm_apply_apply_le s x

variable {T} in
/-- The operator norm of an adjointable map between continuous sections is the supremum of the
operator norms of its fibre maps. -/
theorem norm_le_iff_forall_norm_fiberMap_le {C : ℝ} (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ x, ‖T.fiberMap x‖ ≤ C := by
  refine ⟨fun h x ↦ (T.norm_fiberMap_le x).trans h, fun h ↦ T.opNorm_le_bound hC fun s ↦ ?_⟩
  refine (ContinuousSection.norm_le_iff (by positivity)).2 fun x ↦ ?_
  rw [← fiberMap_apply]
  exact ((T.fiberMap x).le_of_opNorm_le (h x) _).trans (by gcongr; exact s.norm_apply_le x)

/-- The fibre maps of an adjointable map form a bundle map which is continuous in charts. -/
theorem isContinuousBundleMap_fiberMap : IsContinuousBundleMap ℂ F F' id T.fiberMap :=
  isContinuousBundleMap_of_forall_continuousSection continuous_id fun s ↦ by
    simpa using (T s).continuous

/-- Every adjointable map between continuous sections is the action of its fibre maps. -/
@[simp]
theorem adjointableMap_fiberMap [FiniteDimensional ℂ F] [FiniteDimensional ℂ F'] :
    T.isContinuousBundleMap_fiberMap.adjointableMap = T :=
  ext fun s ↦ ContinuousSection.ext fun x ↦ by simp

/-- The fibre maps of the action of a bundle map are the given ones. -/
@[simp]
theorem fiberMap_adjointableMap [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    {A : ∀ x, E x →L[ℂ] E' x} (hA : IsContinuousBundleMap ℂ F F' id A) (x : B) :
    hA.adjointableMap.fiberMap x = A x :=
  (fiberMap_eq_iff _).2 fun s ↦ (hA.adjointableMap_apply_apply s x).symm

@[simp]
theorem fiberMap_zero (x : B) :
    (0 : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E')).fiberMap x =
      0 :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_add
    (S T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E')) (x : B) :
    (S + T).fiberMap x = S.fiberMap x + T.fiberMap x :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_neg (x : B) : (-T).fiberMap x = -T.fiberMap x :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_sub
    (S T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E')) (x : B) :
    (S - T).fiberMap x = S.fiberMap x - T.fiberMap x :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_smul (c : ℂ) (x : B) : (c • T).fiberMap x = c • T.fiberMap x :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_id (x : B) :
    (AdjointableMap.id C(B, ℂ) (ContinuousSection ℂ F E)).fiberMap x = .id ℂ (E x) :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

@[simp]
theorem fiberMap_comp
    (S : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F' E') (ContinuousSection ℂ F'' E''))
    (x : B) : (S.comp T).fiberMap x = S.fiberMap x ∘L T.fiberMap x :=
  (fiberMap_eq_iff _).2 fun s ↦ by simp

/-- The fibre maps of the adjoint are the adjoints of the fibre maps. -/
@[simp]
theorem fiberMap_adjoint [∀ x, CompleteSpace (E x)] [∀ x, CompleteSpace (E' x)] (x : B) :
    T.adjoint.fiberMap x = ContinuousLinearMap.adjoint (T.fiberMap x) := by
  refine (fiberMap_eq_iff _).2 fun t ↦ ext_inner_right ℂ fun v ↦ ?_
  obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
  rw [ContinuousLinearMap.adjoint_inner_left, fiberMap_apply]
  simpa using congr($((T.adjoint_inner_left s t).symm) x)

end AdjointableMap

/-- **Adjointable maps between continuous sections are continuous sections of `Hom(E, E')`.** For
Hermitian vector bundles of finite rank over a compact completely regular base, a continuous section
`A` of the bundle `Hom(E, E')` corresponds to the adjointable map `s ↦ (x ↦ A x (s x))`. -/
def ContinuousSection.homEquivAdjointableMap [CompletelyRegularSpace B] [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ F'] :
    ContinuousSection ℂ (F →L[ℂ] F') (fun x ↦ E x →L[ℂ] E' x) ≃ₗ[ℂ]
      AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E') where
  toFun A := (isContinuousBundleMap_id_iff_continuous_hom.2 A.continuous).adjointableMap
  invFun T := .mk ℂ T.fiberMap
    (isContinuousBundleMap_id_iff_continuous_hom.1 T.isContinuousBundleMap_fiberMap)
  map_add' A A' := AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by simp
  map_smul' c A := AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by simp
  left_inv A := ContinuousSection.ext fun x ↦ by simp
  right_inv T := by simp

section HomEquiv

variable [CompletelyRegularSpace B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']

@[simp]
theorem ContinuousSection.homEquivAdjointableMap_apply_apply
    (A : ContinuousSection ℂ (F →L[ℂ] F') (fun x ↦ E x →L[ℂ] E' x))
    (s : ContinuousSection ℂ F E) (x : B) : homEquivAdjointableMap A s x = A x (s x) :=
  (isContinuousBundleMap_id_iff_continuous_hom.2 A.continuous).adjointableMap_apply_apply s x

@[simp]
theorem ContinuousSection.homEquivAdjointableMap_symm_apply
    (T : AdjointableMap C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E')) (x : B) :
    homEquivAdjointableMap.symm T x = T.fiberMap x :=
  ((T.fiberMap_eq_iff).2 fun s ↦ by
    rw [← homEquivAdjointableMap_apply_apply, LinearEquiv.apply_symm_apply]).symm

end HomEquiv

/-! ### Unitaries and the choice of the metric -/

/-- **The module unitary of an isometric isomorphism of bundles.** Over a compact base, and for `E`
of finite rank, linear isometric isomorphisms `u x : E x ≃ₗᵢ[ℂ] E' x` of the fibres which are
continuous in charts give a unitary isomorphism `s ↦ (x ↦ u x (s x))` between the Hilbert modules of
continuous sections. -/
def IsContinuousBundleMap.cstarModuleUnitary [FiniteDimensional ℂ F] {u : ∀ x, E x ≃ₗᵢ[ℂ] E' x}
    (hu : IsContinuousBundleMap ℂ F F' id
      fun x ↦ ((u x).toContinuousLinearEquiv : E x →L[ℂ] E' x)) :
    CStarModuleUnitary C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E') :=
  .ofSurjective
    (ContinuousSection.compBundleMap (ψ := id) _ fun _ ↦ hu.continuous_section continuous_id)
    (show Function.Surjective _ from fun t ↦ by
      cases isEmpty_or_nonempty B with
      | inl _ => exact ⟨0, ContinuousSection.ext fun x ↦ isEmptyElim x⟩
      | inr h =>
        have := (VectorBundle.finiteDimensional_iff ℂ F' E' h.some).1 <|
          have := VectorBundle.finiteDimensional ℂ F E h.some
          (u h.some).toLinearEquiv.finiteDimensional
        exact ⟨.mk ℂ _ (hu.symm.continuous_section continuous_id t.continuous),
          ContinuousSection.ext fun x ↦ by simp⟩)
    fun s t ↦ ContinuousMap.ext fun x ↦ by simp

@[simp]
theorem IsContinuousBundleMap.cstarModuleUnitary_apply_apply [FiniteDimensional ℂ F]
    {u : ∀ x, E x ≃ₗᵢ[ℂ] E' x} (hu : IsContinuousBundleMap ℂ F F' id
      fun x ↦ ((u x).toContinuousLinearEquiv : E x →L[ℂ] E' x))
    (s : ContinuousSection ℂ F E) (x : B) : hu.cstarModuleUnitary s x = u x (s x) := by
  simp [cstarModuleUnitary]

/-- The adjointable map underlying the module unitary of an isometric isomorphism of bundles is its
action on continuous sections. -/
@[simp]
theorem IsContinuousBundleMap.toAdjointableMap_cstarModuleUnitary [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ F'] {u : ∀ x, E x ≃ₗᵢ[ℂ] E' x}
    (hu : IsContinuousBundleMap ℂ F F' id
      fun x ↦ ((u x).toContinuousLinearEquiv : E x →L[ℂ] E' x)) :
    hu.cstarModuleUnitary.toAdjointableMap = hu.adjointableMap :=
  AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by simp

variable [CompletelyRegularSpace B]

namespace CStarModuleUnitary

variable (U : CStarModuleUnitary C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E'))

/-- **The isometric isomorphism of the fibres given by a module unitary** `U` between the Hilbert
modules of continuous sections: it sends `s x` to `U s x`. -/
def fiberLinearIsometryEquiv (x : B) : E x ≃ₗᵢ[ℂ] E' x where
  toLinearEquiv := .ofLinearMap (U.toAdjointableMap.fiberMap x) (U.symm.toAdjointableMap.fiberMap x)
    (by rw [← ContinuousLinearMap.toLinearMap_comp, ← AdjointableMap.fiberMap_comp]; simp)
    (by rw [← ContinuousLinearMap.toLinearMap_comp, ← AdjointableMap.fiberMap_comp]; simp)
  norm_map' v := by
    obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
    have h := congr(‖$(U.inner_map_map s s) x‖)
    rw [ContinuousSection.norm_inner_self_apply, ContinuousSection.norm_inner_self_apply] at h
    simpa using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

@[simp]
theorem fiberLinearIsometryEquiv_apply (s : ContinuousSection ℂ F E) (x : B) :
    U.fiberLinearIsometryEquiv x (s x) = U s x := by
  simp [fiberLinearIsometryEquiv]

@[simp]
theorem fiberLinearIsometryEquiv_symm (x : B) :
    (U.fiberLinearIsometryEquiv x).symm = U.symm.fiberLinearIsometryEquiv x :=
  LinearIsometryEquiv.ext fun v ↦ by
    obtain ⟨t, rfl⟩ := ContinuousSection.exists_apply_eq (F := F') ℂ v
    rw [fiberLinearIsometryEquiv_apply, LinearIsometryEquiv.symm_apply_eq,
      fiberLinearIsometryEquiv_apply, apply_symm_apply]

@[simp]
theorem fiberLinearIsometryEquiv_refl (x : B) :
    (CStarModuleUnitary.refl C(B, ℂ) (ContinuousSection ℂ F E)).fiberLinearIsometryEquiv x =
      .refl ℂ (E x) :=
  LinearIsometryEquiv.ext fun v ↦ by
    obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
    simp

@[simp]
theorem fiberLinearIsometryEquiv_trans
    (V : CStarModuleUnitary C(B, ℂ) (ContinuousSection ℂ F' E') (ContinuousSection ℂ F'' E''))
    (x : B) : (U.trans V).fiberLinearIsometryEquiv x =
      (U.fiberLinearIsometryEquiv x).trans (V.fiberLinearIsometryEquiv x) :=
  LinearIsometryEquiv.ext fun v ↦ by
    obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
    simp

/-- The fibre isometries of a module unitary are the fibre maps of its adjointable map. -/
theorem coe_fiberLinearIsometryEquiv (x : B) :
    ((U.fiberLinearIsometryEquiv x).toContinuousLinearEquiv : E x →L[ℂ] E' x) =
      U.toAdjointableMap.fiberMap x :=
  (rfl)

theorem isContinuousBundleMap_fiberLinearIsometryEquiv : IsContinuousBundleMap ℂ F F' id
    fun x ↦ ((U.fiberLinearIsometryEquiv x).toContinuousLinearEquiv : E x →L[ℂ] E' x) := by
  simpa only [coe_fiberLinearIsometryEquiv] using U.toAdjointableMap.isContinuousBundleMap_fiberMap

@[simp]
theorem cstarModuleUnitary_fiberLinearIsometryEquiv [FiniteDimensional ℂ F] :
    U.isContinuousBundleMap_fiberLinearIsometryEquiv.cstarModuleUnitary = U :=
  ext fun s ↦ ContinuousSection.ext fun x ↦ by simp

@[simp]
theorem fiberLinearIsometryEquiv_cstarModuleUnitary [FiniteDimensional ℂ F]
    {u : ∀ x, E x ≃ₗᵢ[ℂ] E' x} (hu : IsContinuousBundleMap ℂ F F' id
      fun x ↦ ((u x).toContinuousLinearEquiv : E x →L[ℂ] E' x))
    (x : B) : hu.cstarModuleUnitary.fiberLinearIsometryEquiv x = u x :=
  LinearIsometryEquiv.ext fun v ↦ by
    obtain ⟨s, rfl⟩ := ContinuousSection.exists_apply_eq (F := F) ℂ v
    simp

end CStarModuleUnitary

/-- **Isomorphic Hermitian vector bundles are isometrically isomorphic.** If `e x : E x ≃L[ℂ] E' x`
is an isomorphism between two Hermitian vector bundles of finite rank over a compact completely
regular base, for instance a compact Hausdorff space, then there is an isomorphism which is
isometric on every fibre: the unitary part of the polar decomposition of `e`. -/
theorem IsContinuousBundleMap.exists_linearIsometryEquiv [FiniteDimensional ℂ F]
    {e : ∀ x, E x ≃L[ℂ] E' x}
    (he : IsContinuousBundleMap ℂ F F' id fun x ↦ (e x : E x →L[ℂ] E' x)) :
    ∃ u : ∀ x, E x ≃ₗᵢ[ℂ] E' x, IsContinuousBundleMap ℂ F F' id
      fun x ↦ ((u x).toContinuousLinearEquiv : E x →L[ℂ] E' x) := by
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty B
  · exact ⟨fun x ↦ isEmptyElim x, isContinuousBundleMap_iff.2 fun _ _ _ _ _ x ↦ isEmptyElim x⟩
  have := VectorBundle.finiteDimensional ℂ F E x₀
  have := (VectorBundle.finiteDimensional_iff ℂ F' E' x₀).1 (e x₀).toLinearEquiv.finiteDimensional
  set T := he.adjointableMap
  set S := he.symm.adjointableMap
  have hT : Function.Surjective T := fun t ↦ ⟨S t, ContinuousSection.ext fun x ↦ by simp [T, S]⟩
  have hST : S.comp T = .id _ _ := AdjointableMap.ext fun s ↦ ContinuousSection.ext fun x ↦ by
    simp [T, S]
  -- The adjoint of a left inverse of `T` is a right inverse of the adjoint of `T`.
  have hT' : Function.Surjective T.adjoint := fun s ↦ ⟨S.adjoint s, by
    simpa using DFunLike.congr_fun (congrArg AdjointableMap.adjoint hST) s⟩
  exact ⟨_, (T.polarUnitary hT.denseRange
    hT'.denseRange).isContinuousBundleMap_fiberLinearIsometryEquiv⟩

/-- **Independence of the metric.** The Hilbert `C(B, ℂ)`-modules of continuous sections of two
Hermitian vector bundles of finite rank over a compact completely regular base, for instance a
compact Hausdorff space, are unitarily isomorphic if and only if the bundles are isomorphic, by an
isomorphism which need not respect the metrics. -/
theorem ContinuousSection.nonempty_cstarModuleUnitary_iff [FiniteDimensional ℂ F] :
    Nonempty (CStarModuleUnitary C(B, ℂ) (ContinuousSection ℂ F E) (ContinuousSection ℂ F' E')) ↔
      ∃ e : ∀ x, E x ≃L[ℂ] E' x,
        IsContinuousBundleMap ℂ F F' id fun x ↦ (e x : E x →L[ℂ] E' x) := by
  refine ⟨fun ⟨U⟩ ↦ ⟨_, U.isContinuousBundleMap_fiberLinearIsometryEquiv⟩, fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := he.exists_linearIsometryEquiv
  exact ⟨hu.cstarModuleUnitary⟩

end TauCeti
