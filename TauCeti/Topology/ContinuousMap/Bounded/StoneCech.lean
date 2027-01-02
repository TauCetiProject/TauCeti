/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Extending bounded continuous functions to the Stone–Čech compactification

A bounded continuous function on a topological space `α` with values in a proper normed space `E`
extends uniquely to a continuous function on the Stone–Čech compactification of `α`, because it
takes its values in a compact ball. The extension is linear in the function and preserves the sup
norm, and every continuous function on the compactification arises in this way. So the bounded
continuous functions on `α` are the continuous functions on a compact space, as a normed space and,
when `E` is a normed star ring, as a star algebra.

## Main definitions

* `BoundedContinuousFunction.stoneCechExtendCLM`: the extension, as a continuous linear map.
* `BoundedContinuousFunction.stoneCechLinearIsometryEquiv`: the extension, as a linear isometric
  equivalence `(α →ᵇ E) ≃ₗᵢ[𝕜] C(StoneCech α, E)`. Its inverse is restriction to `α`.
* `BoundedContinuousFunction.stoneCechStarAlgEquiv`: the extension, as an equivalence of star
  algebras. It is isometric, by `BoundedContinuousFunction.isometry_stoneCechStarAlgEquiv`.

## Main results

* `ContinuousMap.ext_stoneCechUnit`: continuous functions on the compactification that agree on `α`
  are equal.
* `BoundedContinuousFunction.stoneCechExtendCLM_apply_stoneCechUnit`: the extension of `g`
  restricts to `g`, and by `BoundedContinuousFunction.stoneCechExtendCLM_apply_eq_iff` it is the
  only continuous function that does.
* `BoundedContinuousFunction.norm_stoneCechExtendCLM_apply`: the extension preserves the norm.
-/

public section

open Metric
open scoped BoundedContinuousFunction

/-- Two continuous functions on the Stone–Čech compactification of `α`, with values in a Hausdorff
space, are equal if they agree on `α`. -/
theorem ContinuousMap.ext_stoneCechUnit {α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [T2Space E] {G G' : C(StoneCech α, E)}
    (h : ∀ t, G (stoneCechUnit t) = G' (stoneCechUnit t)) : G = G' :=
  DFunLike.coe_injective (stoneCech_hom_ext G.continuous G'.continuous (funext h))

noncomputable section

namespace BoundedContinuousFunction

variable {α 𝕜 E : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E]

/-- A bounded continuous function with values in a proper space extends continuously to the
Stone–Čech compactification, with values bounded by its norm. -/
private theorem exists_stoneCech_extension (g : α →ᵇ E) :
    ∃ G : C(StoneCech α, E), (∀ t, G (stoneCechUnit t) = g t) ∧ ∀ s, ‖G s‖ ≤ ‖g‖ := by
  have : CompactSpace (closedBall (0 : E) ‖g‖) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 ‖g‖)
  have hg : Continuous fun t ↦ (⟨g t, mem_closedBall_zero_iff.2 (g.norm_coe_le_norm t)⟩ :
      closedBall (0 : E) ‖g‖) := g.continuous.subtype_mk _
  let G : StoneCech α → closedBall (0 : E) ‖g‖ := stoneCechExtend hg
  exact ⟨⟨fun s ↦ G s, continuous_subtypeVal.comp (continuous_stoneCechExtend hg)⟩,
    fun t ↦ congrArg Subtype.val (congrFun (stoneCechExtend_extends hg) t),
    fun s ↦ mem_closedBall_zero_iff.1 (G s).property⟩

variable (α 𝕜 E) in
/-- The extension of bounded continuous functions with values in a proper normed space to the
Stone–Čech compactification, as a continuous linear map. -/
def stoneCechExtendCLM : (α →ᵇ E) →L[𝕜] C(StoneCech α, E) :=
  LinearMap.mkContinuous
    { toFun g := (exists_stoneCech_extension g).choose
      map_add' g g' := ContinuousMap.ext_stoneCechUnit fun t ↦ by
        rw [_root_.add_apply, (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1, add_apply]
      map_smul' c g := ContinuousMap.ext_stoneCechUnit fun t ↦ by
        rw [_root_.smul_apply, (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1, smul_apply, RingHom.id_apply] } 1 fun g ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg g)).2 (exists_stoneCech_extension g).choose_spec.2

/-- The extension of `g` to the Stone–Čech compactification restricts to `g`. -/
@[simp]
theorem stoneCechExtendCLM_apply_stoneCechUnit (g : α →ᵇ E) (t : α) :
    stoneCechExtendCLM α 𝕜 E g (stoneCechUnit t) = g t :=
  (exists_stoneCech_extension g).choose_spec.1 t

/-- The extension of `g` to the Stone–Čech compactification is the only continuous function that
restricts to `g`. -/
theorem stoneCechExtendCLM_apply_eq_iff {g : α →ᵇ E} {G : C(StoneCech α, E)} :
    stoneCechExtendCLM α 𝕜 E g = G ↔ ∀ t, G (stoneCechUnit t) = g t :=
  ⟨fun h t ↦ by rw [← h, stoneCechExtendCLM_apply_stoneCechUnit],
    fun h ↦ ContinuousMap.ext_stoneCechUnit fun t ↦ by
      rw [stoneCechExtendCLM_apply_stoneCechUnit, h]⟩

/-- The extension to the Stone–Čech compactification preserves the sup norm. -/
@[simp]
theorem norm_stoneCechExtendCLM_apply (g : α →ᵇ E) : ‖stoneCechExtendCLM α 𝕜 E g‖ = ‖g‖ :=
  le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg g)).2 (exists_stoneCech_extension g).choose_spec.2)
    ((norm_le (norm_nonneg _)).2 fun t ↦ by
      rw [← stoneCechExtendCLM_apply_stoneCechUnit (𝕜 := 𝕜) g t]
      exact ContinuousMap.norm_coe_le_norm _ _)

variable (α 𝕜 E) in
/-- The bounded continuous functions on `α`, with values in a proper normed space, are linearly
isometric to the continuous functions on the Stone–Čech compactification of `α`. -/
def stoneCechLinearIsometryEquiv : (α →ᵇ E) ≃ₗᵢ[𝕜] C(StoneCech α, E) :=
  .ofSurjective ⟨(stoneCechExtendCLM α 𝕜 E).toLinearMap, norm_stoneCechExtendCLM_apply⟩ fun G ↦
    ⟨(mkOfCompact G).compContinuous ⟨stoneCechUnit, continuous_stoneCechUnit⟩,
      stoneCechExtendCLM_apply_eq_iff.2 fun _ ↦ rfl⟩

/-- The linear isometric equivalence and the continuous linear extension map agree. -/
theorem stoneCechLinearIsometryEquiv_apply (g : α →ᵇ E) :
    stoneCechLinearIsometryEquiv α 𝕜 E g = stoneCechExtendCLM α 𝕜 E g :=
  (rfl)

/-- The extension of `g` to the Stone–Čech compactification restricts to `g`. -/
@[simp]
theorem stoneCechLinearIsometryEquiv_apply_stoneCechUnit (g : α →ᵇ E) (t : α) :
    stoneCechLinearIsometryEquiv α 𝕜 E g (stoneCechUnit t) = g t :=
  stoneCechExtendCLM_apply_stoneCechUnit g t

/-- The inverse of `stoneCechLinearIsometryEquiv` is restriction to `α`. -/
@[simp]
theorem stoneCechLinearIsometryEquiv_symm_apply (G : C(StoneCech α, E)) (t : α) :
    (stoneCechLinearIsometryEquiv α 𝕜 E).symm G t = G (stoneCechUnit t) := by
  rw [← stoneCechLinearIsometryEquiv_apply_stoneCechUnit (𝕜 := 𝕜),
    LinearIsometryEquiv.apply_symm_apply]

section StarAlgebra

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [NormedStarGroup A]
  [ProperSpace A]

variable (α 𝕜 A) in
/-- The bounded continuous functions on `α`, with values in a proper normed star ring, are
isomorphic as a star algebra to the continuous functions on the Stone–Čech compactification
of `α`. -/
def stoneCechStarAlgEquiv : (α →ᵇ A) ≃⋆ₐ[𝕜] C(StoneCech α, A) where
  __ := (stoneCechLinearIsometryEquiv α 𝕜 A).toLinearEquiv
  map_mul' f g := ContinuousMap.ext_stoneCechUnit fun t ↦ by simp
  map_star' f := ContinuousMap.ext_stoneCechUnit fun t ↦ by simp

/-- The star algebra equivalence and the linear isometric equivalence are the same map. This is not
a simp lemma, because `map_mul` and `map_star` apply only to the star algebra equivalence. -/
theorem coe_stoneCechStarAlgEquiv :
    ⇑(stoneCechStarAlgEquiv α 𝕜 A) = stoneCechLinearIsometryEquiv α 𝕜 A :=
  (rfl)

/-- The extension of `f` to the Stone–Čech compactification restricts to `f`. -/
@[simp]
theorem stoneCechStarAlgEquiv_apply_stoneCechUnit (f : α →ᵇ A) (t : α) :
    stoneCechStarAlgEquiv α 𝕜 A f (stoneCechUnit t) = f t :=
  stoneCechLinearIsometryEquiv_apply_stoneCechUnit f t

/-- The extension of `f` to the Stone–Čech compactification is the only continuous function that
restricts to `f`. -/
theorem stoneCechStarAlgEquiv_apply_eq_iff {f : α →ᵇ A} {G : C(StoneCech α, A)} :
    stoneCechStarAlgEquiv α 𝕜 A f = G ↔ ∀ t, G (stoneCechUnit t) = f t :=
  stoneCechExtendCLM_apply_eq_iff

/-- The star algebra equivalence preserves the sup norm. -/
@[simp]
theorem norm_stoneCechStarAlgEquiv_apply (f : α →ᵇ A) : ‖stoneCechStarAlgEquiv α 𝕜 A f‖ = ‖f‖ :=
  norm_stoneCechExtendCLM_apply f

/-- The star algebra equivalence is an isometry. -/
theorem isometry_stoneCechStarAlgEquiv : Isometry (stoneCechStarAlgEquiv α 𝕜 A) :=
  (stoneCechLinearIsometryEquiv α 𝕜 A).isometry

/-- The inverse of `stoneCechStarAlgEquiv` is restriction to `α`. -/
@[simp]
theorem stoneCechStarAlgEquiv_symm_apply (G : C(StoneCech α, A)) (t : α) :
    (stoneCechStarAlgEquiv α 𝕜 A).symm G t = G (stoneCechUnit t) := by
  rw [← stoneCechStarAlgEquiv_apply_stoneCechUnit (𝕜 := 𝕜), StarAlgEquiv.apply_symm_apply]

end StarAlgebra

end BoundedContinuousFunction
