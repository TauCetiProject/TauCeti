/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import TauCeti.Topology.UniformSpace.Cauchy
import TauCeti.Topology.UniformSpace.UniformEmbedding

/-!
# Almost periodic functions on groups with separately continuous multiplication

A bounded continuous function `f` from a group `G` whose multiplication is separately continuous
(in particular a topological group) to a pseudometric space `E` is almost periodic when its left
translates `x ↦ (y ↦ f (x⁻¹ * y))` form a totally bounded subset of the supremum metric on
`G →ᵇ E`. This file introduces the left and right translates, the predicate
`BoundedContinuousFunction.IsAlmostPeriodic`, and the star subalgebra
`TauCeti.almostPeriodicFunctions` of complex-valued almost periodic functions.

## Main declarations

* `BoundedContinuousFunction.leftTranslate`, `BoundedContinuousFunction.rightTranslate`: the
  left and right translates of a bounded continuous function. They are actions of the group on
  bounded continuous functions, they commute, and they respect the pointwise operations.
* `BoundedContinuousFunction.dist_leftTranslate`, `BoundedContinuousFunction.dist_rightTranslate`:
  translations are isometries for the supremum metric.
* `BoundedContinuousFunction.IsAlmostPeriodic`: total boundedness of the left-translate range.
* `BoundedContinuousFunction.IsAlmostPeriodic.leftTranslate`,
  `BoundedContinuousFunction.IsAlmostPeriodic.rightTranslate`: invariance under translations.
  The `iff` forms are `BoundedContinuousFunction.isAlmostPeriodic_leftTranslate_iff` and
  `BoundedContinuousFunction.isAlmostPeriodic_rightTranslate_iff`.
* `BoundedContinuousFunction.IsAlmostPeriodic.compContinuous`: stability under precomposition with
  a continuous homomorphism of groups with separately continuous multiplication.
* `TauCeti.almostPeriodicFunctions`: the star subalgebra of complex-valued almost periodic
  functions.
* `TauCeti.leftTranslate_mem_almostPeriodicFunctions`,
  `TauCeti.rightTranslate_mem_almostPeriodicFunctions`,
  `TauCeti.compContinuous_mem_almostPeriodicFunctions`: the star subalgebra is stable under
  translations and under precomposition with continuous homomorphisms.
* `TauCeti.isClosed_almostPeriodicFunctions`: this star subalgebra is closed.

## References

* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley, 1989.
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
    dist (rightTranslate x f) (rightTranslate x g) = dist f g := by
  have h (y : G) (f g : G →ᵇ E) : dist (rightTranslate y f) (rightTranslate y g) ≤ dist f g := by
    simpa [rightTranslate_def] using
      (lipschitz_compContinuous (ContinuousMap.mulRight y)).dist_le_mul f g
  exact (h x f g).antisymm (by simpa using h x⁻¹ (rightTranslate x f) (rightTranslate x g))

/-- Left translation preserves the supremum norm. -/
@[simp]
theorem norm_leftTranslate {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    ‖leftTranslate x f‖ = ‖f‖ := by
  simpa using dist_leftTranslate x f 0

/-- Right translation preserves the supremum norm. -/
@[simp]
theorem norm_rightTranslate {E : Type*} [SeminormedAddCommGroup E] (x : G) (f : G →ᵇ E) :
    ‖rightTranslate x f‖ = ‖f‖ := by
  simpa using dist_rightTranslate x f 0

/-- Left and right translations commute. -/
theorem leftTranslate_rightTranslate (x y : G) (f : G →ᵇ E) :
    leftTranslate x (rightTranslate y f) = rightTranslate y (leftTranslate x f) := by
  ext; simp [mul_assoc]

/-- A bounded continuous function is almost periodic when its left-translate range is totally
bounded in the supremum metric. -/
def IsAlmostPeriodic (f : G →ᵇ E) : Prop :=
  TotallyBounded (Set.range fun x : G ↦ leftTranslate x f)

/-- Almost periodicity of `f` is total boundedness of the set of left translates of `f`. -/
theorem isAlmostPeriodic_iff_totallyBounded {f : G →ᵇ E} :
    IsAlmostPeriodic f ↔ TotallyBounded (Set.range fun x : G ↦ leftTranslate x f) :=
  Iff.rfl

/-- A bounded continuous function with values in a complete space is almost periodic iff the
closure of its left-translate range is compact. -/
theorem isAlmostPeriodic_iff_isCompact_closure [CompleteSpace E] {f : G →ᵇ E} :
    IsAlmostPeriodic f ↔
      IsCompact (closure (Set.range fun x : G ↦ leftTranslate x f)) :=
  ⟨fun hf ↦ hf.closure.isCompact_of_isClosed isClosed_closure,
    fun hf ↦ hf.totallyBounded.subset subset_closure⟩

/-- Constant bounded continuous functions are almost periodic. -/
@[simp]
theorem isAlmostPeriodic_const (c : E) :
    IsAlmostPeriodic (BoundedContinuousFunction.const G c) := by
  simp_rw [isAlmostPeriodic_iff_totallyBounded, leftTranslate_const]
  exact Set.finite_range_const.totallyBounded

/-- The set of almost periodic functions is closed in the supremum metric. -/
theorem isClosed_setOf_isAlmostPeriodic :
    IsClosed {f : G →ᵇ E | IsAlmostPeriodic f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hg (ε / 2) (by positivity)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz_t, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨z, hz_t, ?_⟩
  rw [Metric.mem_ball] at hz_ball ⊢
  linarith [dist_leftTranslate x f g, dist_triangle (leftTranslate x f) (leftTranslate x g) z]

namespace IsAlmostPeriodic

/-- Almost periodic functions are closed under addition. -/
theorem add {E : Type*} [SeminormedAddCommGroup E] {f g : G →ᵇ E} (hf : IsAlmostPeriodic f)
    (hg : IsAlmostPeriodic g) : IsAlmostPeriodic (f + g) := by
  refine ((TotallyBounded.prod hf hg).image uniformContinuous_add).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, (leftTranslate_add x f g).symm⟩

/-- Almost periodic functions are closed under multiplication. -/
theorem mul {R : Type*} [NonUnitalSeminormedRing R] {f g : G →ᵇ R} (hf : IsAlmostPeriodic f)
    (hg : IsAlmostPeriodic g) : IsAlmostPeriodic (f * g) := by
  have hfg := TotallyBounded.prod hf hg
  -- Multiplication is uniformly continuous on bounded sets.
  have hmul := hfg.totallyBounded_univ.image
    (uniformContinuousOn_iff_restrict.1 hfg.isBounded.uniformContinuousOn_smul)
  rw [Set.image_univ, Set.range_domRestrict] at hmul
  refine hmul.subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(BoundedContinuousFunction.leftTranslate x f,
    BoundedContinuousFunction.leftTranslate x g), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, ?_⟩
  simp only [Function.uncurry_apply_pair, leftTranslate_mul, smul_eq_mul]

/-- Almost periodic functions are closed under scalar multiplication. -/
theorem smul {𝕜 E : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜) {f : G →ᵇ E} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (c • f) := by
  refine (hf.image (uniformContinuous_const_smul c)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, (leftTranslate_smul x c f).symm⟩

/-- The pointwise star operation, such as complex conjugation, preserves almost periodicity. -/
theorem star {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    {f : G →ᵇ E} (hf : IsAlmostPeriodic f) : IsAlmostPeriodic (star f) := by
  refine (hf.image star_isometry.uniformContinuous).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, (leftTranslate_star x f).symm⟩

/-- Left translation preserves almost periodicity. -/
theorem leftTranslate (x : G) {f : G →ᵇ E} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.leftTranslate x f) := by
  simp_rw [isAlmostPeriodic_iff_totallyBounded, leftTranslate_leftTranslate]
  refine TotallyBounded.subset ?_ hf
  rintro _ ⟨y, rfl⟩
  exact ⟨y * x, rfl⟩

/-- Right translation preserves almost periodicity. -/
theorem rightTranslate (x : G) {f : G →ᵇ E} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.rightTranslate x f) := by
  simp_rw [isAlmostPeriodic_iff_totallyBounded, leftTranslate_rightTranslate]
  rw [Set.range_comp']
  exact hf.image (Isometry.of_dist_eq (dist_rightTranslate x)).uniformContinuous

/-- Precomposing an almost periodic function with a continuous homomorphism of groups with
separately continuous multiplication gives an almost periodic function. -/
theorem compContinuous {H : Type*} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    (φ : H →ₜ* G) {f : G →ᵇ E} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (f.compContinuous φ.toContinuousMap) := by
  refine (hf.image (lipschitz_compContinuous φ.toContinuousMap).uniformContinuous).subset ?_
  rintro _ ⟨h, rfl⟩
  refine ⟨_, ⟨φ h, rfl⟩, ?_⟩
  ext y
  simp

end IsAlmostPeriodic

/-- A left translate is almost periodic exactly when the function is. -/
@[simp]
theorem isAlmostPeriodic_leftTranslate_iff (x : G) {f : G →ᵇ E} :
    IsAlmostPeriodic (leftTranslate x f) ↔ IsAlmostPeriodic f :=
  ⟨fun h ↦ by simpa using h.leftTranslate x⁻¹, fun h ↦ h.leftTranslate x⟩

/-- A right translate is almost periodic exactly when the function is. -/
@[simp]
theorem isAlmostPeriodic_rightTranslate_iff (x : G) {f : G →ᵇ E} :
    IsAlmostPeriodic (rightTranslate x f) ↔ IsAlmostPeriodic f :=
  ⟨fun h ↦ by simpa using h.rightTranslate x⁻¹, fun h ↦ h.rightTranslate x⟩

end BoundedContinuousFunction

namespace TauCeti

open BoundedContinuousFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

variable (G) in
/-- The star subalgebra of almost periodic bounded continuous complex-valued functions on a group
with separately continuous multiplication. -/
noncomputable def almostPeriodicFunctions : StarSubalgebra ℂ (G →ᵇ ℂ) where
  carrier := {f | IsAlmostPeriodic f}
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  algebraMap_mem' := isAlmostPeriodic_const
  star_mem' := fun hf ↦ hf.star

/-- Membership in `almostPeriodicFunctions G` is almost periodicity. -/
@[simp]
theorem mem_almostPeriodicFunctions_iff {f : G →ᵇ ℂ} :
    f ∈ almostPeriodicFunctions G ↔ IsAlmostPeriodic f :=
  Iff.rfl

/-- The left translates of a member of `almostPeriodicFunctions G` are members. -/
theorem leftTranslate_mem_almostPeriodicFunctions (x : G) {f : G →ᵇ ℂ}
    (hf : f ∈ almostPeriodicFunctions G) : leftTranslate x f ∈ almostPeriodicFunctions G :=
  IsAlmostPeriodic.leftTranslate x hf

/-- The right translates of a member of `almostPeriodicFunctions G` are members. -/
theorem rightTranslate_mem_almostPeriodicFunctions (x : G) {f : G →ᵇ ℂ}
    (hf : f ∈ almostPeriodicFunctions G) : rightTranslate x f ∈ almostPeriodicFunctions G :=
  IsAlmostPeriodic.rightTranslate x hf

/-- Precomposition with a continuous homomorphism `H → G` maps `almostPeriodicFunctions G` into
`almostPeriodicFunctions H`. -/
theorem compContinuous_mem_almostPeriodicFunctions {H : Type*} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (φ : H →ₜ* G) {f : G →ᵇ ℂ} (hf : f ∈ almostPeriodicFunctions G) :
    f.compContinuous φ.toContinuousMap ∈ almostPeriodicFunctions H :=
  IsAlmostPeriodic.compContinuous φ hf

/-- The star subalgebra of almost periodic functions is closed. -/
theorem isClosed_almostPeriodicFunctions :
    IsClosed (almostPeriodicFunctions G : Set (G →ᵇ ℂ)) :=
  isClosed_setOf_isAlmostPeriodic

end TauCeti
