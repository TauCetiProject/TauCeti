/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.IsometricSMul
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# Isometric actions: subgroups, completions, continuity and displacement estimates

A subobject of a type `M` acting by isometries (a submonoid, subgroup, subsemigroup, subring, ...)
acts by isometries through the restricted action. Mathlib registers the restricted action itself,
for any `SetLike` subobject, but not this property of it; this instance lets theorems about
isometric actions apply directly to a subgroup, for example to a discrete subgroup of
`PSL(2, ℝ)` acting on the upper half-plane.

An isometric action fixing `0` of a seminormed group preserves the norm. An isometric action is
uniformly continuous in the point, so it extends to the completion
(`UniformSpace.Completion`), where it is again isometric. If the action of a topological monoid
on the original space is jointly continuous, so is the extended action: the orbit maps
`c ↦ c • x` of the dense set of points of the original space are continuous, and each `c • ·` is
`1`-Lipschitz, which is the criterion `continuous_prod_of_dense_continuous_lipschitzWith'`. This
is how a Galois group acting isometrically on a valued field acts continuously on its completion,
as for `ℂ_p`.

For a group acting by isometries, `TauCeti.dist_conj_smul` computes the displacement of a point
`y` by a conjugate `σ g σ⁻¹`: it is the displacement of `σ⁻¹ • y` by `g`.
The product and commutator displacement bounds control short elements of isometric actions;
`TauCeti.dist_smul_le_of_mem_pow` bounds the displacement by a product of `k` elements.
In a commutative group with isometric right translation, `TauCeti.dist_add_sub_eq` records that
translating by `c - c₀` preserves distances to `c₀` and `c`.
With isometric left and right translations, `TauCeti.ediam_image_inv` and `TauCeti.ediam_image_neg`
show that inverting or negating a function preserves its oscillation on any set. In the additive
case the sign action of `ℤˣ`, in which `-1` negates, is isometric
(`Int.instIsIsometricSMulUnits`).
`Metric.injOn_eball_of_forall_add_le_edist_smul` gives ball injectivity for maps whose fibers
are contained in the orbits when every nonidentity displacement bounds the doubled radius.

A group acting by isometries maps to the isometry group `X ≃ᵢ X` by the monoid homomorphism
`IsometryEquiv.constSMulHom`, sending `c` to `IsometryEquiv.constSMul c`; it is injective when
the action is faithful (`IsometryEquiv.constSMulHom_injective`).
-/

public section

open scoped ENNReal

variable {M X : Type*} [PseudoEMetricSpace X]

/-- A ball whose doubled radius is at most the displacement of every nonidentity element
projects injectively under a map whose fibers lie in the orbits of an isometric action. -/
theorem Metric.injOn_eball_of_forall_add_le_edist_smul
    {N : Type*} [Monoid M] [MulAction M X] [IsIsometricSMul M X]
    {q : X → N} {p : X} {r : ℝ≥0∞}
    (hfiber : ∀ ⦃x y⦄, q x = q y → ∃ g : M, g • y = x)
    (hsep : ∀ g : M, g ≠ 1 → r + r ≤ edist (g • p) p) :
    Set.InjOn q (Metric.eball p r) := by
  intro x hx y hy hxy
  obtain ⟨g, rfl⟩ := hfiber hxy
  by_cases hg : g = 1
  · simp [hg]
  · have hlt : edist (g • p) p < r + r := by
      refine (edist_triangle (g • p) (g • y) p).trans_lt ?_
      rw [(isometry_smul X g).edist_eq p y, edist_comm p y]
      exact ENNReal.add_lt_add (Metric.mem_eball.1 hy) (Metric.mem_eball.1 hx)
    exact False.elim (hlt.not_ge (hsep g hg))

/-- An isometric action is uniformly continuous in the point. -/
@[to_additive /-- An isometric additive action is uniformly continuous in the point. -/]
instance (priority := 100) IsIsometricSMul.to_uniformContinuousConstSMul [SMul M X]
    [IsIsometricSMul M X] : UniformContinuousConstSMul M X :=
  ⟨fun c ↦ (isometry_smul X c).uniformContinuous⟩

/-- A subobject `s` of `M` (a submonoid, subgroup, subsemigroup, subring, ...) acts by isometries
through the restricted action `(m : s) • x = (m : M) • x` when `M` does. -/
@[to_additive /-- A subobject `s` of `M` acts by isometries through the restricted additive action
`(m : s) +ᵥ x = (m : M) +ᵥ x` when `M` does. -/]
instance SetLike.isIsometricSMul {S : Type*} [SetLike S M] [SMul M X] [IsIsometricSMul M X]
    (s : S) : IsIsometricSMul s X :=
  ⟨fun m ↦ isometry_smul X (m : M)⟩

/-- The sign action on an additive group with a bi-invariant extended pseudometric is
isometric. -/
instance Int.instIsIsometricSMulUnits {E : Type*} [AddGroup E] [PseudoEMetricSpace E]
    [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] : IsIsometricSMul ℤˣ E where
  isometry_smul u x y := by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp [Units.smul_def]

/-- An isometric action fixing `0` preserves the norm. -/
@[simp]
theorem IsIsometricSMul.norm_smul {E : Type*} [SeminormedAddGroup E] [SMulZeroClass M E]
    [IsIsometricSMul M E] (c : M) (x : E) : ‖c • x‖ = ‖x‖ := by
  simpa using dist_smul c x 0

namespace UniformSpace.Completion

/-- The extension of an isometric action to the completion is isometric. -/
@[to_additive /-- The extension of an isometric additive action to the completion is
isometric. -/]
instance instIsIsometricSMul {X : Type*} [PseudoMetricSpace X] [SMul M X] [IsIsometricSMul M X] :
    IsIsometricSMul M (Completion X) :=
  ⟨fun c ↦ (isometry_smul X c).completion_map⟩

/-- **The completion of a jointly continuous isometric action is jointly continuous.** -/
@[to_additive /-- **The completion of a jointly continuous isometric additive action is jointly
continuous.** -/]
instance continuousSMul_of_isIsometricSMul {X : Type*} [TopologicalSpace M] [PseudoMetricSpace X]
    [SMul M X] [IsIsometricSMul M X] [ContinuousSMul M X] : ContinuousSMul M (Completion X) := by
  -- the orbit maps of the dense set of points of `X` are continuous, and each `c • ·` is
  -- `1`-Lipschitz
  refine ⟨continuous_prod_of_dense_continuous_lipschitzWith' _ 1 (denseRange_coe (X := X))
    (fun c ↦ (isometry_smul (Completion X) c).lipschitzWith) ?_⟩
  rintro _ ⟨y, rfl⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id.smul continuous_const)

end UniformSpace.Completion

namespace IsometryEquiv

variable (G Y : Type*) [PseudoEMetricSpace Y] [Group G] [MulAction G Y] [IsIsometricSMul G Y]

/-- A group acting on `Y` by isometries acts through the monoid homomorphism `G →* (Y ≃ᵢ Y)`
sending `c` to the isometry `IsometryEquiv.constSMul c : y ↦ c • y`. -/
def constSMulHom : G →* (Y ≃ᵢ Y) where
  toFun := constSMul
  map_one' := ext (one_smul G)
  map_mul' c c' := ext (mul_smul c c')

/-- `IsometryEquiv.constSMulHom G Y c` is the isometry `IsometryEquiv.constSMul c`. -/
@[simp]
theorem constSMulHom_apply (c : G) : constSMulHom G Y c = constSMul c :=
  (rfl)

/-- For a faithful action, `IsometryEquiv.constSMulHom` is injective: distinct elements of `G`
act by distinct isometries. -/
theorem constSMulHom_injective [FaithfulSMul G Y] : Function.Injective (constSMulHom G Y) :=
  fun _ _ h ↦ eq_of_smul_eq_smul fun y ↦ DFunLike.congr_fun h y

end IsometryEquiv

namespace TauCeti

open scoped commutatorElement Pointwise

/-- In a group acting by isometries, a conjugate `σ g σ⁻¹` moves `y` as far as `g` moves
`σ⁻¹ • y`. -/
theorem dist_conj_smul {G Y : Type*} [Group G] [PseudoMetricSpace Y] [MulAction G Y]
    [IsIsometricSMul G Y] (σ g : G) (y : Y) :
    dist ((σ * g * σ⁻¹) • y) y = dist (g • σ⁻¹ • y) (σ⁻¹ • y) := by
  rw [← dist_smul σ⁻¹, mul_smul, mul_smul, inv_smul_smul]

/-- The displacement by a product is at most the sum of the two displacements. -/
@[to_additive /-- The displacement by a sum is at most the sum of the two displacements. -/]
theorem dist_mul_smul_le {G Y : Type*} [Semigroup G] [PseudoMetricSpace Y] [SemigroupAction G Y]
    [IsIsometricSMul G Y] (g h : G) (y : Y) :
    dist ((g * h) • y) y ≤ dist (g • y) y + dist (h • y) y := by
  simpa only [mul_smul, dist_smul, add_comm] using
    dist_triangle (g • h • y) (g • y) y

/-- For an isometric action, a product of `k` elements each moving `x` a distance at most `ε`
moves `x` a distance at most `k ε`. -/
@[to_additive /-- For an isometric additive action, a sum of `k` elements each moving `x` a distance
at most `ε` moves `x` a distance at most `k ε`. -/]
theorem dist_smul_le_of_mem_pow {M X : Type*} [Monoid M] [PseudoMetricSpace X] [MulAction M X]
    [IsIsometricSMul M X] {x : X} {ε : ℝ} {k : ℕ} {g : M}
    (hg : g ∈ {γ : M | dist (γ • x) x ≤ ε} ^ k) : dist (g • x) x ≤ k * ε := by
  rw [← nsmul_eq_mul]
  exact Set.le_nsmul_of_mem_pow (d := fun g : M ↦ dist (g • x) x) (by simp)
    (fun a b ↦ dist_mul_smul_le a b x) (fun _ h ↦ h) k hg

/-- For an isometric group action, the distance between two points of an orbit is the
displacement of the base point by the quotient of the two group elements. -/
@[to_additive /-- For an isometric additive group action, the distance between two points of an
orbit is the displacement of the base point by the difference of the two group elements. -/]
theorem dist_smul_smul_eq_dist_inv_mul_smul {G Y : Type*} [Group G] [PseudoMetricSpace Y]
    [MulAction G Y] [IsIsometricSMul G Y] (a b : G) (y : Y) :
    dist (a • y) (b • y) = dist ((a⁻¹ * b) • y) y := by
  rw [← dist_smul a ((a⁻¹ * b) • y) y, mul_smul, smul_inv_smul, dist_comm]

/-- A commutator moves a point by at most twice the sum of the factor displacements. -/
theorem dist_commutatorElement_smul_le {G Y : Type*} [Group G] [PseudoMetricSpace Y]
    [MulAction G Y] [IsIsometricSMul G Y] (g h : G) (y : Y) :
    dist (⁅g, h⁆ • y) y ≤ 2 * (dist (g • y) y + dist (h • y) y) := by
  have dist_inv (k : G) : dist (k⁻¹ • y) y = dist (k • y) y := by
    rw [← dist_smul k, smul_inv_smul, dist_comm]
  have h₁ := dist_mul_smul_le (g * h * g⁻¹) h⁻¹ y
  have h₂ := dist_mul_smul_le (g * h) g⁻¹ y
  have h₃ := dist_mul_smul_le g h y
  rw [dist_inv] at h₁ h₂
  rw [commutatorElement_def]
  linarith

/-- The translation by `c - c₀`, which takes `c₀` to `c`, preserves distances: the distance from
`x + (c - c₀)` to `c` is the distance from `x` to `c₀`. -/
theorem dist_add_sub_eq {E : Type*} [AddCommGroup E] [PseudoMetricSpace E]
    [IsIsometricVAdd Eᵃᵒᵖ E] (x c c₀ : E) :
    dist (x + (c - c₀)) c = dist x c₀ := by
  rw [← dist_add_right x c₀ (c - c₀), add_sub_cancel]

/-- Inverting a function preserves its oscillation on any set. -/
@[to_additive (attr := simp↓) /-- Negating a function preserves its oscillation on any set. -/]
theorem ediam_image_inv {α E : Type*} [Group E] [PseudoEMetricSpace E]
    [IsIsometricSMul E E] [IsIsometricSMul Eᵐᵒᵖ E] (F : α → E) (s : Set α) :
    Metric.ediam ((F⁻¹) '' s) = Metric.ediam (F '' s) := by
  rw [Pi.inv_def, ← Set.image_image (fun x : E ↦ x⁻¹) F, isometry_inv.ediam_image]

end TauCeti
