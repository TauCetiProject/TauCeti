/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Orthogonal direct sums of Hermitian vector bundles

Let `𝕜` be `ℝ` or `ℂ` (an `RCLike` field), and `E₁`, `E₂` vector bundles over `B` whose fibres are
inner product spaces over `𝕜`. Their direct sum `E₁ ×ᵇ E₂` has the fibres `E₁ x × E₂ x`, which
carry the sup norm of the product, not an inner product. This file defines a copy
`TauCeti.HermitianSum 𝕜 E₁ E₂` of `E₁ ×ᵇ E₂` on whose fibres the inner product is the orthogonal
sum

`⟪(v₁, v₂), (w₁, w₂)⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`

(`TauCeti.HermitianSum.inner_apply`), so `‖(v₁, v₂)‖² = ‖v₁‖² + ‖v₂‖²`
(`TauCeti.HermitianSum.norm_sq_apply`). For `𝕜 = ℝ` this is the orthogonal sum of Riemannian
bundles, for `𝕜 = ℂ` that of Hermitian bundles; the field is a parameter of the copy because the
norm of a fibre is built from the inner product over `𝕜`. The copy unfolds to `E₁ ×ᵇ E₂`
definitionally, with the same addition, scalar actions, fibre topology, total-space topology and
vector-bundle structures; the norm of a fibre is built so that its topology is the product topology
itself (`InnerProductSpace.Core.toNormedAddCommGroupOfTopology`), as for Mathlib's Riemannian
bundles. `TauCeti.HermitianSum.toProd` is the identity of a fibre, as a linear equivalence onto the
product. The fibre norm of the copy is continuous when those of `E₁` and `E₂` are
(`TauCeti.ContinuousFiberNorm`).

The smooth structure, the smoothness of the summed metric and the smooth sections of the copy are
in `TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum`.

## Main definitions

* `TauCeti.HermitianSum 𝕜 E₁ E₂`: the direct sum of two bundles with inner products over `𝕜` on
  their fibres, with the orthogonal sum of their metrics.
* `TauCeti.HermitianSum.toProd`: the identity of a fibre, onto `E₁ x × E₂ x`.
* `TauCeti.HermitianSum.toProdL`: the same, as a continuous linear equivalence, continuous on
  total spaces (`TauCeti.HermitianSum.continuous_totalSpaceMk_toProdL`).
* `TauCeti.HermitianSum.inl`, `TauCeti.HermitianSum.inr`: the isometric inclusions `v ↦ (v, 0)`
  and `v ↦ (0, v)` of the fibres of the summands, continuous on total spaces
  (`TauCeti.HermitianSum.continuous_totalSpaceMk_inl`,
  `TauCeti.HermitianSum.continuous_totalSpaceMk_inr`).
* `TauCeti.HermitianSum.fstL`, `TauCeti.HermitianSum.sndL`: the projections of a fibre onto the
  fibres of the summands, of norm at most `1`, continuous on total spaces
  (`TauCeti.HermitianSum.continuous_totalSpaceMk_fstL`,
  `TauCeti.HermitianSum.continuous_totalSpaceMk_sndL`).

## Main results

* `TauCeti.HermitianSum.inner_apply`, `TauCeti.HermitianSum.norm_sq_apply`: the fibre metric is the
  orthogonal sum.
* `TauCeti.HermitianSum.norm_toProd_fst_le`, `TauCeti.HermitianSum.norm_toProd_snd_le`: the
  components of a vector have norm at most its norm.
* `TauCeti.HermitianSum.inl_add_inr`: a vector is the sum of the inclusions of its components.
* `TauCeti.HermitianSum.isContinuousBundleMap_fstL`,
  `TauCeti.HermitianSum.isContinuousBundleMap_sndL`,
  `TauCeti.HermitianSum.isContinuousBundleMap_inl`,
  `TauCeti.HermitianSum.isContinuousBundleMap_inr`: the projections and the inclusions are bundle
  maps continuous in charts over the identity of the base.
* `TauCeti.exists_continuousLinearEquiv_hermitianSum_of_isCompl`: a bundle is isomorphic to the
  direct sum of two complementary subbundles, by `(v, w) ↦ v + w`.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type*} {𝕜 : Type*} {E₁ E₂ : B → Type*}

-- The copy must unfold to `E₁ ×ᵇ E₂` and its instances to those of the product, so that the
-- bundle structure and the smooth sections of the product are those of the copy. The field `𝕜`
-- does not enter the type, only the norm and inner product of its fibres.
/-- The direct sum of two bundles `E₁`, `E₂` whose fibres are inner product spaces over `𝕜`: a copy
of `E₁ ×ᵇ E₂` whose fibres carry the orthogonal sum `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the inner products of
the summands, in place of the sup norm of the product. -/
@[expose] def HermitianSum (_𝕜 : Type*) (E₁ E₂ : B → Type*) (x : B) : Type _ :=
  E₁ x × E₂ x

namespace HermitianSum

/-! ### The fibres -/

section Fibre

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]

instance (x : B) : AddCommGroup (HermitianSum 𝕜 E₁ E₂ x) :=
  inferInstanceAs (AddCommGroup (E₁ x × E₂ x))

/-- The product topology on a fibre, from which the norm of the fibre is built. -/
@[expose, reducible] def topologicalSpace (x : B) : TopologicalSpace (HermitianSum 𝕜 E₁ E₂ x) :=
  inferInstanceAs (TopologicalSpace (E₁ x × E₂ x))

attribute [local instance] topologicalSpace

/-- The fibres are topological groups for the product topology. -/
theorem isTopologicalAddGroup (x : B) : IsTopologicalAddGroup (HermitianSum 𝕜 E₁ E₂ x) :=
  inferInstanceAs (IsTopologicalAddGroup (E₁ x × E₂ x))

variable [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]

instance (x : B) : Module 𝕜 (HermitianSum 𝕜 E₁ E₂ x) :=
  inferInstanceAs (Module 𝕜 (E₁ x × E₂ x))

/-- Multiplication by a scalar is continuous for the product topology. -/
theorem continuousConstSMul (x : B) : ContinuousConstSMul 𝕜 (HermitianSum 𝕜 E₁ E₂ x) :=
  inferInstanceAs (ContinuousConstSMul 𝕜 (E₁ x × E₂ x))

attribute [local instance] isTopologicalAddGroup continuousConstSMul

/-- The identity of a fibre of `HermitianSum 𝕜 E₁ E₂`, as a linear equivalence onto the product
`E₁ x × E₂ x`. -/
@[expose] def toProd (x : B) : HermitianSum 𝕜 E₁ E₂ x ≃ₗ[𝕜] E₁ x × E₂ x :=
  LinearEquiv.refl 𝕜 (E₁ x × E₂ x)

theorem toProd_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : toProd x v = v :=
  (rfl)

theorem toProd_symm_apply (x : B) (v : E₁ x × E₂ x) : (toProd (𝕜 := 𝕜) x).symm v = v :=
  (rfl)

/-- The fibres of the orthogonal sum of two bundles with finite-dimensional fibres are
finite-dimensional. -/
instance (x : B) [FiniteDimensional 𝕜 (E₁ x)] [FiniteDimensional 𝕜 (E₂ x)] :
    FiniteDimensional 𝕜 (HermitianSum 𝕜 E₁ E₂ x) :=
  (toProd x).symm.finiteDimensional

/-- The orthogonal sum `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the inner products of the summands, as the core
of an inner product on a fibre of `HermitianSum 𝕜 E₁ E₂`. -/
@[instance_reducible] def innerCore (x : B) :
    InnerProductSpace.Core 𝕜 (HermitianSum 𝕜 E₁ E₂ x) where
  inner v w := ⟪(toProd x v).1, (toProd x w).1⟫_𝕜 + ⟪(toProd x v).2, (toProd x w).2⟫_𝕜
  conj_inner_symm v w := by simp
  re_inner_nonneg v := by
    rw [map_add]
    exact add_nonneg inner_self_nonneg inner_self_nonneg
  add_left u v w := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  smul_left u v c := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left]
    ring
  definite v h := by
    have h' : ((‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 : ℝ) : 𝕜) = 0 := by
      rw [← h]
      simp [inner_self_eq_norm_sq_to_K]
    have h₀ : ‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 = 0 := by exact_mod_cast h'
    have h₁ : ‖(toProd x v).1‖ = 0 := by nlinarith [norm_nonneg (toProd x v).1]
    have h₂ : ‖(toProd x v).2‖ = 0 := by nlinarith [norm_nonneg (toProd x v).2]
    exact (toProd x).injective (Prod.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂))

/-- The inner product core is the orthogonal sum of the inner products of the components. -/
private theorem innerCore_inner (x : B) (v w : HermitianSum 𝕜 E₁ E₂ x) :
    (innerCore x).inner v w =
      ⟪(toProd x v).1, (toProd x w).1⟫_𝕜 + ⟪(toProd x v).2, (toProd x w).2⟫_𝕜 :=
  (rfl)

/-- The quadratic form of the inner product core is continuous at `0` for the product
topology. -/
theorem continuousAt_innerCore (x : B) :
    ContinuousAt (fun v : HermitianSum 𝕜 E₁ E₂ x ↦ (innerCore x).inner v v) 0 := by
  simp only [innerCore_inner]
  have h₁ : Continuous fun v : HermitianSum 𝕜 E₁ E₂ x ↦ (toProd x v).1 := continuous_fst
  have h₂ : Continuous fun v : HermitianSum 𝕜 E₁ E₂ x ↦ (toProd x v).2 := continuous_snd
  exact ((h₁.inner h₁).add (h₂.inner h₂)).continuousAt

/-- The unit ball of the inner product core is bounded for the product topology, so the norm of
the core defines the product topology. -/
theorem isVonNBounded_innerCore (x : B) :
    Bornology.IsVonNBounded 𝕜
      {v : HermitianSum 𝕜 E₁ E₂ x | RCLike.re ((innerCore x).inner v v) < 1} := by
  -- The set lies in the unit ball of the sup norm of the product.
  refine (NormedSpace.isVonNBounded_ball 𝕜 (E₁ x × E₂ x) 1).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, innerCore_inner, map_add, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq] at hv
  have h₁ : ‖(toProd x v).1‖ < 1 := by
    nlinarith [norm_nonneg (toProd x v).1, sq_nonneg ‖(toProd x v).2‖]
  have h₂ : ‖(toProd x v).2‖ < 1 := by
    nlinarith [norm_nonneg (toProd x v).2, sq_nonneg ‖(toProd x v).1‖]
  exact (mem_ball_zero_iff (a := toProd x v)).2 (max_lt h₁ h₂)

/-- The norm of the orthogonal sum, whose topology is the product topology. -/
instance (x : B) : NormedAddCommGroup (HermitianSum 𝕜 E₁ E₂ x) :=
  (innerCore x).toNormedAddCommGroupOfTopology (continuousAt_innerCore x)
    (isVonNBounded_innerCore x)

/-- The inner product `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the orthogonal sum. -/
instance (x : B) : InnerProductSpace 𝕜 (HermitianSum 𝕜 E₁ E₂ x) :=
  .ofCoreOfTopology (innerCore x) (continuousAt_innerCore x) (isVonNBounded_innerCore x)

/-- **The metric of `HermitianSum 𝕜 E₁ E₂` is the orthogonal sum** of the metrics of `E₁` and
`E₂`. -/
@[simp]
theorem inner_apply (x : B) (v w : HermitianSum 𝕜 E₁ E₂ x) :
    ⟪v, w⟫_𝕜 = ⟪(toProd x v).1, (toProd x w).1⟫_𝕜 + ⟪(toProd x v).2, (toProd x w).2⟫_𝕜 :=
  (rfl)

/-- The squared norm of `(v₁, v₂)` in `HermitianSum 𝕜 E₁ E₂` is `‖v₁‖² + ‖v₂‖²`. -/
theorem norm_sq_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) :
    ‖v‖ ^ 2 = ‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := 𝕜)]
  push_cast
  rw [← inner_self_eq_norm_sq_to_K, inner_apply, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]

/-- The first component of `v` in `HermitianSum 𝕜 E₁ E₂` has norm at most `‖v‖`. -/
theorem norm_toProd_fst_le (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : ‖(toProd x v).1‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_apply x v]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The second component of `v` in `HermitianSum 𝕜 E₁ E₂` has norm at most `‖v‖`. -/
theorem norm_toProd_snd_le (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : ‖(toProd x v).2‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_apply x v]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Fibre

/-! ### The bundle -/

section Bundle

variable [RCLike 𝕜] [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)] [TopologicalSpace B]
  {V₁ : Type*} [NormedAddCommGroup V₁] {V₂ : Type*} [NormedAddCommGroup V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]

/-- The total space of `HermitianSum 𝕜 E₁ E₂` is that of `E₁ ×ᵇ E₂`. -/
instance : TopologicalSpace (TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (V₁ × V₂) (E₁ ×ᵇ E₂)))

omit [TopologicalSpace B] in
/-- The fibre norm of `HermitianSum 𝕜 E₁ E₂` is continuous when those of `E₁` and `E₂` are. -/
instance [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂] :
    ContinuousFiberNorm (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) := by
  -- The fibre norm is `√(‖v₁‖² + ‖v₂‖²)`, and the components depend continuously on the point
  -- of the total space, whose topology is that of `E₁ ×ᵇ E₂`.
  have hc := (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous
  have h₁ : Continuous fun z : TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) ↦
      ‖(toProd z.proj z.snd).1‖ :=
    (ContinuousFiberNorm.continuous_norm (F := V₁) (E := E₁)).comp (continuous_fst.comp hc)
  have h₂ : Continuous fun z : TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) ↦
      ‖(toProd z.proj z.snd).2‖ :=
    (ContinuousFiberNorm.continuous_norm (F := V₂) (E := E₂)).comp (continuous_snd.comp hc)
  refine ⟨((h₁.pow 2).add (h₂.pow 2)).sqrt.congr fun z ↦ ?_⟩
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [← norm_sq_apply, Real.sqrt_sq (norm_nonneg _)]

variable [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]

instance : FiberBundle (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) :=
  inferInstanceAs (FiberBundle (V₁ × V₂) (E₁ ×ᵇ E₂))

instance [NormedSpace 𝕜 V₁] [NormedSpace 𝕜 V₂] [VectorBundle 𝕜 V₁ E₁] [VectorBundle 𝕜 V₂ E₂] :
    VectorBundle 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) :=
  inferInstanceAs (VectorBundle 𝕜 (V₁ × V₂) (E₁ ×ᵇ E₂))

end Bundle

/-! ### The summand inclusions and projections -/

section Inclusion

variable [RCLike 𝕜] [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]

/-- The identity of a fibre of `HermitianSum 𝕜 E₁ E₂`, as a continuous linear equivalence onto the
product `E₁ x × E₂ x`: the topology of the norm of the fibre is the product topology. -/
def toProdL (x : B) : HermitianSum 𝕜 E₁ E₂ x ≃L[𝕜] E₁ x × E₂ x where
  toLinearEquiv := toProd x
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem toProdL_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : toProdL x v = toProd x v :=
  (rfl)

@[simp]
theorem toProdL_symm_apply (x : B) (v : E₁ x × E₂ x) :
    (toProdL (𝕜 := 𝕜) x).symm v = (toProd x).symm v :=
  (rfl)

variable (𝕜 E₂) in
/-- The inclusion `v ↦ (v, 0)` of the fibre of `E₁` into the fibre of `HermitianSum 𝕜 E₁ E₂`, a
linear isometry for the orthogonal sum of the metrics. -/
def inl (x : B) : E₁ x →ₗᵢ[𝕜] HermitianSum 𝕜 E₁ E₂ x where
  toLinearMap := (toProd x).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 (E₁ x) (E₂ x)
  norm_map' v := by
    have h := norm_sq_apply (𝕜 := 𝕜) x ((toProd (E₂ := E₂) x).symm (v, (0 : E₂ x)))
    rw [LinearEquiv.apply_symm_apply, norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

variable (𝕜 E₁) in
/-- The inclusion `v ↦ (0, v)` of the fibre of `E₂` into the fibre of `HermitianSum 𝕜 E₁ E₂`, a
linear isometry for the orthogonal sum of the metrics. -/
def inr (x : B) : E₂ x →ₗᵢ[𝕜] HermitianSum 𝕜 E₁ E₂ x where
  toLinearMap := (toProd x).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 (E₁ x) (E₂ x)
  norm_map' v := by
    have h := norm_sq_apply (𝕜 := 𝕜) x ((toProd (E₁ := E₁) x).symm ((0 : E₁ x), v))
    rw [LinearEquiv.apply_symm_apply, norm_zero, zero_pow two_ne_zero, zero_add] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

@[simp]
theorem toProd_inl (x : B) (v : E₁ x) :
    toProd (E₂ := E₂) x (inl 𝕜 E₂ x v) = (v, (0 : E₂ x)) :=
  LinearEquiv.apply_symm_apply _ _

@[simp]
theorem toProd_inr (x : B) (v : E₂ x) :
    toProd (E₁ := E₁) x (inr 𝕜 E₁ x v) = ((0 : E₁ x), v) :=
  LinearEquiv.apply_symm_apply _ _

/-- A vector of `HermitianSum 𝕜 E₁ E₂` is the sum of the inclusions of its components. -/
theorem inl_add_inr (x : B) (v : E₁ x) (w : E₂ x) :
    inl 𝕜 E₂ x v + inr 𝕜 E₁ x w = (toProd x).symm (v, w) :=
  (toProd x).injective (by simp)

variable (𝕜 E₁ E₂) in
/-- The projection of a fibre of `HermitianSum 𝕜 E₁ E₂` onto the fibre of `E₁`, of norm at most
`1`. -/
def fstL (x : B) : HermitianSum 𝕜 E₁ E₂ x →L[𝕜] E₁ x :=
  (LinearMap.fst 𝕜 (E₁ x) (E₂ x) ∘ₗ (toProd x).toLinearMap).mkContinuous 1
    fun v ↦ (one_mul ‖v‖).symm ▸ norm_toProd_fst_le x v

variable (𝕜 E₁ E₂) in
/-- The projection of a fibre of `HermitianSum 𝕜 E₁ E₂` onto the fibre of `E₂`, of norm at most
`1`. -/
def sndL (x : B) : HermitianSum 𝕜 E₁ E₂ x →L[𝕜] E₂ x :=
  (LinearMap.snd 𝕜 (E₁ x) (E₂ x) ∘ₗ (toProd x).toLinearMap).mkContinuous 1
    fun v ↦ (one_mul ‖v‖).symm ▸ norm_toProd_snd_le x v

/-- `TauCeti.HermitianSum.fstL` takes the first component. -/
@[simp]
theorem fstL_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : fstL 𝕜 E₁ E₂ x v = (toProd x v).1 :=
  (rfl)

/-- `TauCeti.HermitianSum.sndL` takes the second component. -/
@[simp]
theorem sndL_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) : sndL 𝕜 E₁ E₂ x v = (toProd x v).2 :=
  (rfl)

/-- The projection onto the fibre of `E₁` has norm at most `1`. -/
theorem norm_fstL_le (x : B) : ‖fstL 𝕜 E₁ E₂ x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The projection onto the fibre of `E₂` has norm at most `1`. -/
theorem norm_sndL_le (x : B) : ‖sndL 𝕜 E₁ E₂ x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable [TopologicalSpace B] {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]
  [FiberBundle V₁ E₁] [FiberBundle V₂ E₂] [VectorBundle 𝕜 V₁ E₁] [VectorBundle 𝕜 V₂ E₂]

omit [NormedSpace 𝕜 V₁] [VectorBundle 𝕜 V₁ E₁] in
variable (V₂) in
/-- The inclusion `v ↦ (v, 0)` of `E₁` into `HermitianSum 𝕜 E₁ E₂` is continuous on total
spaces. -/
theorem continuous_totalSpaceMk_inl :
    Continuous fun v : TotalSpace V₁ E₁ ↦
      TotalSpace.mk' (V₁ × V₂) (E := HermitianSum 𝕜 E₁ E₂) v.proj (inl 𝕜 E₂ v.proj v.snd) :=
  (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous_iff.2
    (continuous_id.prodMk ((Trivialization.continuous_zeroSection (R := 𝕜) (F := V₂) (E := E₂)).comp
      (FiberBundle.continuous_proj V₁ E₁)))

omit [NormedSpace 𝕜 V₂] [VectorBundle 𝕜 V₂ E₂] in
variable (V₁) in
/-- The inclusion `v ↦ (0, v)` of `E₂` into `HermitianSum 𝕜 E₁ E₂` is continuous on total
spaces. -/
theorem continuous_totalSpaceMk_inr :
    Continuous fun v : TotalSpace V₂ E₂ ↦
      TotalSpace.mk' (V₁ × V₂) (E := HermitianSum 𝕜 E₁ E₂) v.proj (inr 𝕜 E₁ v.proj v.snd) :=
  (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous_iff.2
    (((Trivialization.continuous_zeroSection (R := 𝕜) (F := V₁) (E := E₁)).comp
      (FiberBundle.continuous_proj V₂ E₂)).prodMk continuous_id)

omit [TopologicalSpace B] [NormedAddCommGroup V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₁]
  [NormedSpace 𝕜 V₂] [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]
  [VectorBundle 𝕜 V₁ E₁] [VectorBundle 𝕜 V₂ E₂] in
/-- The identity `TauCeti.HermitianSum.toProdL` of the fibres is continuous on total spaces, from
`HermitianSum 𝕜 E₁ E₂` to `E₁ ×ᵇ E₂`. -/
theorem continuous_totalSpaceMk_toProdL :
    Continuous fun v : TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) ↦
      TotalSpace.mk' (V₁ × V₂) (E := E₁ ×ᵇ E₂) v.proj (toProdL v.proj v.snd) :=
  -- The total space of `HermitianSum 𝕜 E₁ E₂` is that of `E₁ ×ᵇ E₂`, and `toProdL` is the identity.
  continuous_id

-- The total space of `HermitianSum 𝕜 E₁ E₂` is by definition that of `E₁ ×ᵇ E₂`, embedded in the
-- product of the total spaces of the summands, and `toProd` is the identity of a fibre.
omit [TopologicalSpace B] [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂]
  [NormedSpace 𝕜 V₂] [FiberBundle V₁ E₁] [FiberBundle V₂ E₂] [VectorBundle 𝕜 V₁ E₁]
  [VectorBundle 𝕜 V₂ E₂] in
/-- The projections onto the fibres of `E₁` are continuous on total spaces. -/
theorem continuous_totalSpaceMk_fstL :
    Continuous fun v : TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) ↦
      TotalSpace.mk' V₁ v.proj (fstL 𝕜 E₁ E₂ v.proj v.snd) :=
  (continuous_fst.comp (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous).congr
    fun _ ↦ by rw [fstL_apply]; rfl

omit [TopologicalSpace B] [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂]
  [NormedSpace 𝕜 V₂] [FiberBundle V₁ E₁] [FiberBundle V₂ E₂] [VectorBundle 𝕜 V₁ E₁]
  [VectorBundle 𝕜 V₂ E₂] in
/-- The projections onto the fibres of `E₂` are continuous on total spaces. -/
theorem continuous_totalSpaceMk_sndL :
    Continuous fun v : TotalSpace (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) ↦
      TotalSpace.mk' V₂ v.proj (sndL 𝕜 E₁ E₂ v.proj v.snd) :=
  (continuous_snd.comp (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous).congr
    fun _ ↦ by rw [sndL_apply]; rfl

/-- The projection onto the fibres of `E₁` is a bundle map continuous in charts over the identity
of the base. -/
theorem isContinuousBundleMap_fstL :
    IsContinuousBundleMap 𝕜 (V₁ × V₂) V₁ id (fstL 𝕜 E₁ E₂) :=
  isContinuousBundleMap_id_of_continuous continuous_totalSpaceMk_fstL

/-- The projection onto the fibres of `E₂` is a bundle map continuous in charts over the identity
of the base. -/
theorem isContinuousBundleMap_sndL :
    IsContinuousBundleMap 𝕜 (V₁ × V₂) V₂ id (sndL 𝕜 E₁ E₂) :=
  isContinuousBundleMap_id_of_continuous continuous_totalSpaceMk_sndL

variable (E₂ V₂) in
/-- The inclusion `v ↦ (v, 0)` of `E₁` into `HermitianSum 𝕜 E₁ E₂` is a bundle map continuous in
charts over the identity of the base. -/
theorem isContinuousBundleMap_inl :
    IsContinuousBundleMap 𝕜 V₁ (V₁ × V₂) (E := E₁) (E' := HermitianSum 𝕜 E₁ E₂) id
      fun x ↦ (inl 𝕜 E₂ x).toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (continuous_totalSpaceMk_inl V₂)

variable (E₁ V₁) in
/-- The inclusion `v ↦ (0, v)` of `E₂` into `HermitianSum 𝕜 E₁ E₂` is a bundle map continuous in
charts over the identity of the base. -/
theorem isContinuousBundleMap_inr :
    IsContinuousBundleMap 𝕜 V₂ (V₁ × V₂) (E := E₂) (E' := HermitianSum 𝕜 E₁ E₂) id
      fun x ↦ (inr 𝕜 E₁ x).toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (continuous_totalSpaceMk_inr V₁)

end Inclusion

/-! ### Complex bundles as real bundles -/

section Complex

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] [TopologicalSpace B]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]
  [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]

-- The real structure of a fibre is the restriction of its complex structure
-- (`NormedSpace.complexToReal`), as for the summands; for `𝕜 = ℝ` the instance over `𝕜` is the
-- real one.
/-- For complex bundles, `HermitianSum ℂ E₁ E₂` is a real vector bundle when `E₁` and `E₂` are. -/
instance [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ V₂ E₂] :
    VectorBundle ℝ (V₁ × V₂) (HermitianSum ℂ E₁ E₂) :=
  inferInstanceAs (VectorBundle ℝ (V₁ × V₂) (E₁ ×ᵇ E₂))

end Complex

end HermitianSum

/-! ### Complementary subbundles -/

section IsCompl

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)]

/-- **A bundle is the direct sum of two complementary subbundles.** If the subspaces `W x` and
`W' x` of the fibres of `E` are complementary, and their total spaces carry topologies for which
the inclusions into `E` are continuous, then `(v, w) ↦ v + w` is a family of continuous linear
equivalences `HermitianSum 𝕜 W W' x ≃L E x`, continuous as a map of total spaces. -/
theorem exists_continuousLinearEquiv_hermitianSum_of_isCompl [FiberBundle F E]
    [VectorBundle 𝕜 F E] [FiniteDimensional 𝕜 F] {F₁ F₂ : Type*} {W W' : Π x, Submodule 𝕜 (E x)}
    (h : ∀ x, IsCompl (W x) (W' x))
    [TopologicalSpace (TotalSpace F₁ fun x ↦ W x)] [TopologicalSpace (TotalSpace F₂ fun x ↦ W' x)]
    (hW : Continuous fun v : TotalSpace F₁ (fun x ↦ W x) ↦
      TotalSpace.mk' F v.proj (v.snd : E v.proj))
    (hW' : Continuous fun v : TotalSpace F₂ (fun x ↦ W' x) ↦
      TotalSpace.mk' F v.proj (v.snd : E v.proj)) :
    ∃ Φ : Π x, HermitianSum 𝕜 (fun x ↦ W x) (fun x ↦ W' x) x ≃L[𝕜] E x,
      (∀ x v, Φ x v = ((HermitianSum.toProd x v).1 : E x) + (HermitianSum.toProd x v).2) ∧
      Continuous fun v : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 (fun x ↦ W x) fun x ↦ W' x) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd) := by
  have (x : B) : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  let e (x : B) : HermitianSum 𝕜 (fun x ↦ W x) (fun x ↦ W' x) x ≃ₗ[𝕜] E x :=
    (HermitianSum.toProd x).trans ((W x).prodEquivOfIsCompl _ (h x))
  have (x : B) : FiniteDimensional 𝕜 (HermitianSum 𝕜 (fun x ↦ W x) (fun x ↦ W' x) x) :=
    (e x).symm.finiteDimensional
  have he (x : B) (v : HermitianSum 𝕜 (fun x ↦ W x) (fun x ↦ W' x) x) :
      e x v = ((HermitianSum.toProd x v).1 : E x) + (HermitianSum.toProd x v).2 :=
    (W x).coe_prodEquivOfIsCompl' _ (h x) _
  refine ⟨fun x ↦ (e x).toContinuousLinearEquiv, fun x v ↦ he x v, ?_⟩
  have hdiag := (FiberBundle.Prod.isInducing_diag F₁ (fun x ↦ W x) F₂ fun x ↦ W' x).continuous
  -- `HermitianSum.toProd` is the identity of a fibre, so the components of `v.snd` are its
  -- components as a pair.
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', he, HermitianSum.toProd_apply]
  exact (hW.comp (continuous_fst.comp hdiag)).add_totalSpace 𝕜
    (hW'.comp (continuous_snd.comp hdiag))

end IsCompl

end TauCeti
