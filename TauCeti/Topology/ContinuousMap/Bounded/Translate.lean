/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Translations of bounded continuous functions

Right translation precomposes with right multiplication. On a group, left translation
precomposes with left multiplication by the inverse. The two actions commute and preserve
the supremum distance. Both commute with pullback along continuous homomorphisms.
-/

public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {G E : Type*} [TopologicalSpace G] [PseudoMetricSpace E]

section RightTranslate

/-- The right translate of `f` by `x`, `(R_x f) y = f (y * x)`. -/
noncomputable def rightTranslate [Mul G] [SeparatelyContinuousMul G] (x : G) (f : G →ᵇ E) :
    G →ᵇ E :=
  f.compContinuous (ContinuousMap.mulRight x)

/-- The right translate `R_x f` is the composition of `f` with right multiplication by `x`. -/
theorem rightTranslate_def [Mul G] [SeparatelyContinuousMul G] (x : G) (f : G →ᵇ E) :
    rightTranslate x f = f.compContinuous (ContinuousMap.mulRight x) :=
  (rfl)

/-- The value of the right translate `R_x f` at `y` is `f (y * x)`. -/
@[simp]
theorem rightTranslate_apply [Mul G] [SeparatelyContinuousMul G] (x : G) (f : G →ᵇ E) (y : G) :
    rightTranslate x f y = f (y * x) := by
  simp [rightTranslate_def]

/-- Right translation by `1` is the identity. -/
@[simp]
theorem rightTranslate_one [MulOneClass G] [SeparatelyContinuousMul G] (f : G →ᵇ E) :
    rightTranslate 1 f = f := by
  ext; simp

/-- Right translations compose by `R_x (R_y f) = R_{xy} f`. -/
@[simp]
theorem rightTranslate_rightTranslate [Semigroup G] [SeparatelyContinuousMul G] (x y : G)
    (f : G →ᵇ E) : rightTranslate x (rightTranslate y f) = rightTranslate (x * y) f := by
  ext; simp [mul_assoc]

/-- Right translation does not change constant functions. -/
@[simp]
theorem rightTranslate_const [Mul G] [SeparatelyContinuousMul G] (x : G) (c : E) :
    rightTranslate x (const G c) = const G c := by
  ext; simp

/-- The right translates of `0` are `0`. -/
@[simp]
theorem rightTranslate_zero [Mul G] [SeparatelyContinuousMul G] [Zero E] (x : G) :
    rightTranslate x (0 : G →ᵇ E) = 0 := by
  ext; simp

/-- Right translation commutes with negation. -/
@[simp]
theorem rightTranslate_neg [Mul G] [SeparatelyContinuousMul G]
    {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    rightTranslate x (-f) = -rightTranslate x f := by
  ext; simp

/-- Right translation commutes with subtraction. -/
@[simp]
theorem rightTranslate_sub [Mul G] [SeparatelyContinuousMul G]
    {E : Type*} [SeminormedAddCommGroup E] (x : G) (f g : G →ᵇ E) :
    rightTranslate x (f - g) = rightTranslate x f - rightTranslate x g := by
  ext; simp

/-- Right translation is additive. -/
@[simp]
theorem rightTranslate_add [Mul G] [SeparatelyContinuousMul G]
    {E : Type*} [SeminormedAddCommGroup E] (x : G) (f g : G →ᵇ E) :
    rightTranslate x (f + g) = rightTranslate x f + rightTranslate x g := by
  ext; simp

/-- Right translation is multiplicative. -/
@[simp]
theorem rightTranslate_mul [Mul G] [SeparatelyContinuousMul G]
    {R : Type*} [NonUnitalSeminormedRing R] (x : G) (f g : G →ᵇ R) :
    rightTranslate x (f * g) = rightTranslate x f * rightTranslate x g := by
  ext; simp

/-- Right translation commutes with scalar multiplication. -/
@[simp]
theorem rightTranslate_smul [Mul G] [SeparatelyContinuousMul G]
    {𝕜 E : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] (x : G) (c : 𝕜) (f : G →ᵇ E) :
    rightTranslate x (c • f) = c • rightTranslate x f := by
  ext; simp

/-- Right translation commutes with the pointwise star operation. -/
@[simp]
theorem rightTranslate_star [Mul G] [SeparatelyContinuousMul G]
    {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] (x : G) (f : G →ᵇ E) :
    rightTranslate x (star f) = star (rightTranslate x f) := by
  ext; simp

/-- Right translation commutes with pullback along a continuous monoid homomorphism. -/
theorem rightTranslate_compContinuous [Monoid G] [SeparatelyContinuousMul G]
    {H : Type*} [Monoid H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    (φ : H →ₜ* G) (h : H) (f : G →ᵇ E) :
    rightTranslate h (f.compContinuous φ.toContinuousMap) =
      (rightTranslate (φ h) f).compContinuous φ.toContinuousMap := by
  ext y
  simp

/-- Right translation preserves the supremum distance if right multiplication is surjective. -/
theorem dist_rightTranslate_of_surjective [Mul G] [SeparatelyContinuousMul G]
    (x : G) (hx : Function.Surjective (· * x)) (f g : G →ᵇ E) :
    dist (rightTranslate x f) (rightTranslate x g) = dist f g := by
  refine le_antisymm ?_ ((dist_le dist_nonneg).2 ?_)
  · simpa [rightTranslate_def] using
      (lipschitz_compContinuous (ContinuousMap.mulRight x)).dist_le_mul f g
  · intro y
    obtain ⟨z, rfl⟩ := hx y
    simpa only [rightTranslate_apply] using
      dist_coe_le_dist (f := rightTranslate x f) (g := rightTranslate x g) z

/-- Right translation preserves the supremum norm if right multiplication is surjective. -/
theorem norm_rightTranslate_of_surjective [Mul G] [SeparatelyContinuousMul G]
    {E : Type*} [SeminormedAddCommGroup E] (x : G) (hx : Function.Surjective (· * x))
    (f : G →ᵇ E) : ‖rightTranslate x f‖ = ‖f‖ := by
  simpa using dist_rightTranslate_of_surjective x hx f 0

end RightTranslate

variable [Group G] [SeparatelyContinuousMul G]

/-- The left translate of `f` by `x`, `(L_x f) y = f (x⁻¹ * y)`. -/
noncomputable def leftTranslate (x : G) (f : G →ᵇ E) : G →ᵇ E :=
  f.compContinuous (ContinuousMap.mulLeft x⁻¹)

/-- The left translate `L_x f` is the composition of `f` with left multiplication by `x⁻¹`. -/
theorem leftTranslate_def (x : G) (f : G →ᵇ E) :
    leftTranslate x f = f.compContinuous (ContinuousMap.mulLeft x⁻¹) :=
  (rfl)

/-- The value of the left translate `L_x f` at `y` is `f (x⁻¹ * y)`. -/
@[simp]
theorem leftTranslate_apply (x : G) (f : G →ᵇ E) (y : G) :
    leftTranslate x f y = f (x⁻¹ * y) := by
  simp [leftTranslate_def]

/-- Left translation by `1` is the identity. -/
@[simp]
theorem leftTranslate_one (f : G →ᵇ E) : leftTranslate 1 f = f := by
  ext; simp

/-- Left translations compose by `L_x (L_y f) = L_{xy} f`. -/
@[simp]
theorem leftTranslate_leftTranslate (x y : G) (f : G →ᵇ E) :
    leftTranslate x (leftTranslate y f) = leftTranslate (x * y) f := by
  ext; simp [mul_assoc]

/-- Left translation does not change constant functions. -/
@[simp]
theorem leftTranslate_const (x : G) (c : E) : leftTranslate x (const G c) = const G c := by
  ext; simp

/-- The left translates of `0` are `0`. -/
@[simp]
theorem leftTranslate_zero [Zero E] (x : G) : leftTranslate x (0 : G →ᵇ E) = 0 := by
  ext; simp

/-- Left translation commutes with negation. -/
@[simp]
theorem leftTranslate_neg {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    leftTranslate x (-f) = -leftTranslate x f := by
  ext; simp

/-- Left translation commutes with subtraction. -/
@[simp]
theorem leftTranslate_sub {E : Type*} [SeminormedAddCommGroup E] (x : G) (f g : G →ᵇ E) :
    leftTranslate x (f - g) = leftTranslate x f - leftTranslate x g := by
  ext; simp

/-- Left translation is additive. -/
@[simp]
theorem leftTranslate_add {E : Type*} [SeminormedAddCommGroup E] (x : G) (f g : G →ᵇ E) :
    leftTranslate x (f + g) = leftTranslate x f + leftTranslate x g := by
  ext; simp

/-- Left translation is multiplicative. -/
@[simp]
theorem leftTranslate_mul {R : Type*} [NonUnitalSeminormedRing R] (x : G) (f g : G →ᵇ R) :
    leftTranslate x (f * g) = leftTranslate x f * leftTranslate x g := by
  ext; simp

/-- Left translation commutes with scalar multiplication. -/
@[simp]
theorem leftTranslate_smul {𝕜 E : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E]
    [Zero E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] (x : G) (c : 𝕜) (f : G →ᵇ E) :
    leftTranslate x (c • f) = c • leftTranslate x f := by
  ext; simp

/-- Left translation commutes with the pointwise star operation. -/
@[simp]
theorem leftTranslate_star {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] (x : G) (f : G →ᵇ E) :
    leftTranslate x (star f) = star (leftTranslate x f) := by
  ext; simp

/-- Left translation is an isometry for the supremum metric. -/
@[simp]
theorem dist_leftTranslate (x : G) (f g : G →ᵇ E) :
    dist (leftTranslate x f) (leftTranslate x g) = dist f g := by
  have h (y : G) (f g : G →ᵇ E) : dist (leftTranslate y f) (leftTranslate y g) ≤ dist f g := by
    simpa [leftTranslate_def] using
      (lipschitz_compContinuous (ContinuousMap.mulLeft y⁻¹)).dist_le_mul f g
  exact (h x f g).antisymm (by simpa using h x⁻¹ (leftTranslate x f) (leftTranslate x g))

/-- Right translation is an isometry for the supremum metric. -/
@[simp]
theorem dist_rightTranslate (x : G) (f g : G →ᵇ E) :
    dist (rightTranslate x f) (rightTranslate x g) = dist f g :=
  dist_rightTranslate_of_surjective x (mul_right_surjective x) f g

/-- Left translation preserves the supremum norm. -/
@[simp]
theorem norm_leftTranslate {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    ‖leftTranslate x f‖ = ‖f‖ := by
  simpa using dist_leftTranslate x f 0

/-- Right translation preserves the supremum norm. -/
@[simp]
theorem norm_rightTranslate {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    ‖rightTranslate x f‖ = ‖f‖ :=
  norm_rightTranslate_of_surjective x (mul_right_surjective x) f

/-- Left and right translations commute. -/
theorem leftTranslate_rightTranslate (x y : G) (f : G →ᵇ E) :
    leftTranslate x (rightTranslate y f) = rightTranslate y (leftTranslate x f) := by
  ext; simp [mul_assoc]

/-- Left translation commutes with pullback along a continuous group homomorphism. -/
theorem leftTranslate_compContinuous {H : Type*} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (φ : H →ₜ* G) (h : H) (f : G →ᵇ E) :
    leftTranslate h (f.compContinuous φ.toContinuousMap) =
      (leftTranslate (φ h) f).compContinuous φ.toContinuousMap := by
  ext y
  simp

end BoundedContinuousFunction
