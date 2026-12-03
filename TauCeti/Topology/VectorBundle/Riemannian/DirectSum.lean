/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Orthogonal direct sums of Hermitian vector bundles

Let `E₁`, `E₂` be complex vector bundles over `B` whose fibres are complex inner product spaces.
Their direct sum `E₁ ×ᵇ E₂` has the fibres `E₁ x × E₂ x`, which carry the sup norm of the
product, not an inner product. This file defines a copy `TauCeti.HermitianSum E₁ E₂` of
`E₁ ×ᵇ E₂` on whose fibres the inner product is the orthogonal sum

`⟪(v₁, v₂), (w₁, w₂)⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`

(`TauCeti.HermitianSum.inner_apply`), so `‖(v₁, v₂)‖² = ‖v₁‖² + ‖v₂‖²`
(`TauCeti.HermitianSum.norm_sq_apply`). The copy unfolds to `E₁ ×ᵇ E₂` definitionally, with the
same addition, scalar action, fibre topology, total-space topology and vector-bundle structure;
the norm of a fibre is built so that its topology is the product topology itself
(`InnerProductSpace.Core.toNormedAddCommGroupOfTopology`), as for Mathlib's Riemannian bundles.
`TauCeti.HermitianSum.toProd` is the identity of a fibre, as a linear equivalence onto the
product. The fibre norm of the copy is continuous when those of `E₁` and `E₂` are
(`TauCeti.ContinuousFiberNorm`).

The smooth structure, the smoothness of the summed metric and the smooth sections of the copy are
in `TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum`.

## Main definitions

* `TauCeti.HermitianSum E₁ E₂`: the direct sum of two Hermitian bundles, with the orthogonal sum
  of their metrics.
* `TauCeti.HermitianSum.toProd`: the identity of a fibre, onto `E₁ x × E₂ x`.

## Main results

* `TauCeti.HermitianSum.inner_apply`, `TauCeti.HermitianSum.norm_sq_apply`: the fibre metric is the
  orthogonal sum.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type*} {E₁ E₂ : B → Type*}

-- The copy must unfold to `E₁ ×ᵇ E₂` and its instances to those of the product, so that the
-- bundle structure and the smooth sections of the product are those of the copy.
/-- The direct sum of two Hermitian bundles `E₁`, `E₂`: a copy of `E₁ ×ᵇ E₂` whose fibres carry the
orthogonal sum `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the inner products of the summands, in place of the sup
norm of the product. -/
@[expose] def HermitianSum (E₁ E₂ : B → Type*) (x : B) : Type _ :=
  E₁ x × E₂ x

namespace HermitianSum

/-! ### The fibres -/

section Fibre

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]

instance (x : B) : AddCommGroup (HermitianSum E₁ E₂ x) :=
  inferInstanceAs (AddCommGroup (E₁ x × E₂ x))

variable [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]

instance (x : B) : Module ℂ (HermitianSum E₁ E₂ x) :=
  inferInstanceAs (Module ℂ (E₁ x × E₂ x))

omit [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] in
/-- The product topology on a fibre, from which the norm of the fibre is built. -/
@[expose, reducible] def topologicalSpace (x : B) : TopologicalSpace (HermitianSum E₁ E₂ x) :=
  inferInstanceAs (TopologicalSpace (E₁ x × E₂ x))

attribute [local instance] topologicalSpace

omit [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] in
/-- The fibres are topological groups for the product topology. -/
theorem isTopologicalAddGroup (x : B) : IsTopologicalAddGroup (HermitianSum E₁ E₂ x) :=
  inferInstanceAs (IsTopologicalAddGroup (E₁ x × E₂ x))

/-- Multiplication by a complex number is continuous for the product topology. -/
theorem continuousConstSMul (x : B) : ContinuousConstSMul ℂ (HermitianSum E₁ E₂ x) :=
  inferInstanceAs (ContinuousConstSMul ℂ (E₁ x × E₂ x))

attribute [local instance] isTopologicalAddGroup continuousConstSMul

/-- The identity of a fibre of `HermitianSum E₁ E₂`, as a linear equivalence onto the product
`E₁ x × E₂ x`. -/
@[expose] def toProd (x : B) : HermitianSum E₁ E₂ x ≃ₗ[ℂ] E₁ x × E₂ x :=
  LinearEquiv.refl ℂ (E₁ x × E₂ x)

theorem toProd_apply (x : B) (v : HermitianSum E₁ E₂ x) : toProd x v = v :=
  (rfl)

theorem toProd_symm_apply (x : B) (v : E₁ x × E₂ x) : (toProd x).symm v = v :=
  (rfl)

/-- The orthogonal sum `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the inner products of the summands, as the core
of an inner product on a fibre of `HermitianSum E₁ E₂`. -/
@[instance_reducible] def innerCore (x : B) : InnerProductSpace.Core ℂ (HermitianSum E₁ E₂ x) where
  inner v w := ⟪(toProd x v).1, (toProd x w).1⟫_ℂ + ⟪(toProd x v).2, (toProd x w).2⟫_ℂ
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
    have h' : ((‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h]
      simp [inner_self_eq_norm_sq_to_K]
    have h₀ : ‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 = 0 := by exact_mod_cast h'
    have h₁ : ‖(toProd x v).1‖ = 0 := by nlinarith [norm_nonneg (toProd x v).1]
    have h₂ : ‖(toProd x v).2‖ = 0 := by nlinarith [norm_nonneg (toProd x v).2]
    exact (toProd x).injective (Prod.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂))

/-- The inner product core is the orthogonal sum of the inner products of the components. -/
private theorem innerCore_inner (x : B) (v w : HermitianSum E₁ E₂ x) :
    (innerCore x).inner v w =
      ⟪(toProd x v).1, (toProd x w).1⟫_ℂ + ⟪(toProd x v).2, (toProd x w).2⟫_ℂ :=
  (rfl)

/-- The quadratic form of the inner product core is continuous at `0` for the product
topology. -/
theorem continuousAt_innerCore (x : B) :
    ContinuousAt (fun v : HermitianSum E₁ E₂ x ↦ (innerCore x).inner v v) 0 := by
  simp only [innerCore_inner]
  have h₁ : Continuous fun v : HermitianSum E₁ E₂ x ↦ (toProd x v).1 := continuous_fst
  have h₂ : Continuous fun v : HermitianSum E₁ E₂ x ↦ (toProd x v).2 := continuous_snd
  exact ((h₁.inner h₁).add (h₂.inner h₂)).continuousAt

/-- The unit ball of the inner product core is bounded for the product topology, so the norm of
the core defines the product topology. -/
theorem isVonNBounded_innerCore (x : B) :
    Bornology.IsVonNBounded ℂ
      {v : HermitianSum E₁ E₂ x | RCLike.re ((innerCore x).inner v v) < 1} := by
  -- The set lies in the unit ball of the sup norm of the product.
  refine (NormedSpace.isVonNBounded_ball ℂ (E₁ x × E₂ x) 1).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, innerCore_inner, map_add, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq] at hv
  have h₁ : ‖(toProd x v).1‖ < 1 := by
    nlinarith [norm_nonneg (toProd x v).1, sq_nonneg ‖(toProd x v).2‖]
  have h₂ : ‖(toProd x v).2‖ < 1 := by
    nlinarith [norm_nonneg (toProd x v).2, sq_nonneg ‖(toProd x v).1‖]
  exact (mem_ball_zero_iff (a := toProd x v)).2 (max_lt h₁ h₂)

/-- The norm of the orthogonal sum, whose topology is the product topology. -/
instance (x : B) : NormedAddCommGroup (HermitianSum E₁ E₂ x) :=
  (innerCore x).toNormedAddCommGroupOfTopology (continuousAt_innerCore x)
    (isVonNBounded_innerCore x)

/-- The inner product `⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of the orthogonal sum. -/
instance (x : B) : InnerProductSpace ℂ (HermitianSum E₁ E₂ x) :=
  .ofCoreOfTopology (innerCore x) (continuousAt_innerCore x) (isVonNBounded_innerCore x)

/-- **The metric of `HermitianSum E₁ E₂` is the orthogonal sum** of the metrics of `E₁` and
`E₂`. -/
@[simp]
theorem inner_apply (x : B) (v w : HermitianSum E₁ E₂ x) :
    ⟪v, w⟫_ℂ = ⟪(toProd x v).1, (toProd x w).1⟫_ℂ + ⟪(toProd x v).2, (toProd x w).2⟫_ℂ :=
  (rfl)

/-- The squared norm of `(v₁, v₂)` in `HermitianSum E₁ E₂` is `‖v₁‖² + ‖v₂‖²`. -/
theorem norm_sq_apply (x : B) (v : HermitianSum E₁ E₂ x) :
    ‖v‖ ^ 2 = ‖(toProd x v).1‖ ^ 2 + ‖(toProd x v).2‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ)]
  push_cast
  rw [← inner_self_eq_norm_sq_to_K, inner_apply, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]

end Fibre

/-! ### The bundle -/

section Bundle

variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] [TopologicalSpace B]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  [TopologicalSpace (TotalSpace V₁ E₁)] [TopologicalSpace (TotalSpace V₂ E₂)]

/-- The total space of `HermitianSum E₁ E₂` is that of `E₁ ×ᵇ E₂`. -/
instance : TopologicalSpace (TotalSpace (V₁ × V₂) (HermitianSum E₁ E₂)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (V₁ × V₂) (E₁ ×ᵇ E₂)))

omit [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, InnerProductSpace ℂ (E₂ x)] [TopologicalSpace B]
  [NormedSpace ℂ V₁] [NormedSpace ℂ V₂] in
/-- The fibre norm of `HermitianSum E₁ E₂` is continuous when those of `E₁` and `E₂` are. -/
instance [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂] :
    ContinuousFiberNorm (V₁ × V₂) (HermitianSum E₁ E₂) := by
  -- The fibre norm is `√(‖v₁‖² + ‖v₂‖²)`, and the components depend continuously on the point
  -- of the total space, whose topology is that of `E₁ ×ᵇ E₂`.
  have hc := (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous
  have h₁ : Continuous fun z : TotalSpace (V₁ × V₂) (HermitianSum E₁ E₂) ↦
      ‖(toProd z.proj z.snd).1‖ :=
    (ContinuousFiberNorm.continuous_norm (F := V₁) (E := E₁)).comp (continuous_fst.comp hc)
  have h₂ : Continuous fun z : TotalSpace (V₁ × V₂) (HermitianSum E₁ E₂) ↦
      ‖(toProd z.proj z.snd).2‖ :=
    (ContinuousFiberNorm.continuous_norm (F := V₂) (E := E₂)).comp (continuous_snd.comp hc)
  refine ⟨((h₁.pow 2).add (h₂.pow 2)).sqrt.congr fun z ↦ ?_⟩
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [← norm_sq_apply, Real.sqrt_sq (norm_nonneg _)]

variable [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]

instance : FiberBundle (V₁ × V₂) (HermitianSum E₁ E₂) :=
  inferInstanceAs (FiberBundle (V₁ × V₂) (E₁ ×ᵇ E₂))

instance [VectorBundle ℂ V₁ E₁] [VectorBundle ℂ V₂ E₂] :
    VectorBundle ℂ (V₁ × V₂) (HermitianSum E₁ E₂) :=
  inferInstanceAs (VectorBundle ℂ (V₁ × V₂) (E₁ ×ᵇ E₂))

instance [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ V₂ E₂] :
    VectorBundle ℝ (V₁ × V₂) (HermitianSum E₁ E₂) :=
  inferInstanceAs (VectorBundle ℝ (V₁ × V₂) (E₁ ×ᵇ E₂))


end Bundle

end HermitianSum

end TauCeti
