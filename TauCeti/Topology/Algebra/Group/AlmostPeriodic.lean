/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Almost periodic functions on groups with separately continuous multiplication

A bounded continuous complex-valued function `f` on a group `G` whose multiplication is separately
continuous (in particular on a topological group) is almost periodic when its left translates
`x ↦ (y ↦ f (x⁻¹ * y))` form a totally bounded subset of the supremum metric on
`G →ᵇ ℂ`. This file introduces the left and right translates, the predicate
`BoundedContinuousFunction.IsAlmostPeriodic`, and the star subalgebra
`BoundedContinuousFunction.almostPeriodicFunctions` of almost periodic functions.

## Main declarations

* `BoundedContinuousFunction.leftTranslate`, `BoundedContinuousFunction.rightTranslate`: the
  left and right translates of a bounded continuous function.
* `BoundedContinuousFunction.IsAlmostPeriodic`: total boundedness of the left-translate range.
* `BoundedContinuousFunction.almostPeriodicFunctions`: the star subalgebra of almost periodic
  functions.
* `BoundedContinuousFunction.isClosed_almostPeriodicFunctions`: this star subalgebra is closed.
* `BoundedContinuousFunction.IsAlmostPeriodic.leftTranslate`,
  `BoundedContinuousFunction.IsAlmostPeriodic.rightTranslate`: invariance under translations.
* `BoundedContinuousFunction.IsAlmostPeriodic.comp`: stability under pullback along a continuous
  homomorphism of groups with separately continuous multiplication.

## References

* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley, 1989.
-/

public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The left translate of `f` by `x`, `(L_x f) y = f (x⁻¹ * y)`. -/
@[expose] noncomputable def leftTranslate (x : G) (f : G →ᵇ ℂ) : G →ᵇ ℂ :=
  f.compContinuous (ContinuousMap.mulLeft x⁻¹)

/-- The right translate of `f` by `x`, `(R_x f) y = f (y * x)`. -/
@[expose] noncomputable def rightTranslate (x : G) (f : G →ᵇ ℂ) : G →ᵇ ℂ :=
  f.compContinuous (ContinuousMap.mulRight x)

/-- The value of the left translate `L_x f` at `y` is `f (x⁻¹ * y)`. -/
@[simp]
theorem leftTranslate_apply (x : G) (f : G →ᵇ ℂ) (y : G) :
    leftTranslate x f y = f (x⁻¹ * y) :=
  rfl

/-- The value of the right translate `R_x f` at `y` is `f (y * x)`. -/
@[simp]
theorem rightTranslate_apply (x : G) (f : G →ᵇ ℂ) (y : G) :
    rightTranslate x f y = f (y * x) :=
  rfl

/-- A bounded continuous function is almost periodic when its left-translate range is totally
bounded in the supremum metric. -/
def IsAlmostPeriodic (f : G →ᵇ ℂ) : Prop :=
  TotallyBounded (Set.range fun x : G ↦ leftTranslate x f)

/-- Almost periodicity of `f` is total boundedness of the set of left translates of `f`. -/
theorem isAlmostPeriodic_iff_totallyBounded {f : G →ᵇ ℂ} :
    IsAlmostPeriodic f ↔ TotallyBounded (Set.range fun x : G ↦ leftTranslate x f) :=
  Iff.rfl

/-- A bounded continuous function is almost periodic iff the closure of its left-translate range
is compact. -/
theorem isAlmostPeriodic_iff_isCompact_closure {f : G →ᵇ ℂ} :
    IsAlmostPeriodic f ↔
      IsCompact (closure (Set.range fun x : G ↦ leftTranslate x f)) :=
  ⟨fun hf ↦ hf.closure.isCompact_of_isClosed isClosed_closure,
    fun hf ↦ hf.totallyBounded.subset subset_closure⟩

/-- Constant bounded continuous functions are almost periodic. -/
@[simp]
theorem isAlmostPeriodic_const (c : ℂ) :
    IsAlmostPeriodic (BoundedContinuousFunction.const G c) := by
  change TotallyBounded (Set.range fun _ : G ↦ BoundedContinuousFunction.const G c)
  exact Set.finite_range_const.totallyBounded

/-- The set of almost periodic functions is closed in the supremum metric. -/
theorem isClosed_setOf_isAlmostPeriodic :
    IsClosed {f : G →ᵇ ℂ | IsAlmostPeriodic f} := by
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
  have hxy : dist (leftTranslate x f) (leftTranslate x g) ≤ dist f g := by
    simpa [leftTranslate] using
      (lipschitz_compContinuous (ContinuousMap.mulLeft x⁻¹)).dist_le_mul f g
  linarith [dist_triangle (leftTranslate x f) (leftTranslate x g) z]

namespace IsAlmostPeriodic

/-- Almost periodic functions are closed under addition. -/
theorem add {f g : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (f + g) := by
  have hfK := isAlmostPeriodic_iff_isCompact_closure.mp hf
  have hgK := isAlmostPeriodic_iff_isCompact_closure.mp hg
  refine (hfK.add hgK).totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.add_mem_add (subset_closure (Set.mem_range_self x))
    (subset_closure (Set.mem_range_self x))

/-- Almost periodic functions are closed under multiplication. -/
theorem mul {f g : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (f * g) := by
  have hfK := isAlmostPeriodic_iff_isCompact_closure.mp hf
  have hgK := isAlmostPeriodic_iff_isCompact_closure.mp hg
  refine (hfK.mul hgK).totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mul_mem_mul (subset_closure (Set.mem_range_self x))
    (subset_closure (Set.mem_range_self x))

/-- Almost periodic functions are closed under scalar multiplication. -/
theorem smul (c : ℂ) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (c • f) := by
  refine (hf.image (uniformContinuous_const_smul c)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

/-- Complex conjugation preserves almost periodicity. -/
theorem star {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (star f) := by
  refine (hf.image star_isometry.uniformContinuous).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

/-- Left translation preserves almost periodicity. -/
theorem leftTranslate (x : G) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.leftTranslate x f) := by
  have h (y : G) : BoundedContinuousFunction.leftTranslate y
      (BoundedContinuousFunction.leftTranslate x f) =
        BoundedContinuousFunction.leftTranslate (y * x) f := by
    ext z
    simp [mul_assoc]
  simp_rw [IsAlmostPeriodic, h]
  exact ((mul_right_surjective x).range_comp
    fun z ↦ BoundedContinuousFunction.leftTranslate z f) ▸ hf

/-- Right translation preserves almost periodicity. -/
theorem rightTranslate (x : G) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.rightTranslate x f) := by
  have h (y : G) : BoundedContinuousFunction.leftTranslate y
      (BoundedContinuousFunction.rightTranslate x f) =
        BoundedContinuousFunction.rightTranslate x
          (BoundedContinuousFunction.leftTranslate y f) := by
    ext z
    simp [mul_assoc]
  simp_rw [IsAlmostPeriodic, h]
  rw [Set.range_comp']
  exact hf.image (lipschitz_compContinuous (ContinuousMap.mulRight x)).uniformContinuous

/-- Pulling back an almost periodic function along a continuous homomorphism of groups with
separately continuous multiplication preserves almost periodicity. -/
theorem comp {H : Type*} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    (φ : H →* G) (hφ : Continuous φ) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (f.compContinuous ⟨φ, hφ⟩) := by
  refine (hf.image (lipschitz_compContinuous (⟨φ, hφ⟩ : C(H, G))).uniformContinuous).subset ?_
  rintro _ ⟨h, rfl⟩
  refine ⟨_, ⟨φ h, rfl⟩, ?_⟩
  ext y
  simp

end IsAlmostPeriodic

/-- The star subalgebra of almost periodic bounded continuous functions on a group with separately
continuous multiplication. -/
noncomputable def almostPeriodicFunctions (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    StarSubalgebra ℂ (G →ᵇ ℂ) where
  carrier := {f | IsAlmostPeriodic f}
  add_mem' := fun hf hg ↦ hf.add hg
  zero_mem' := isAlmostPeriodic_const 0
  mul_mem' := fun hf hg ↦ hf.mul hg
  one_mem' := isAlmostPeriodic_const 1
  algebraMap_mem' := fun c ↦ by
    have hconst : algebraMap ℂ (G →ᵇ ℂ) c = BoundedContinuousFunction.const G c := by
      ext y
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hconst]
    exact isAlmostPeriodic_const c
  star_mem' := fun hf ↦ hf.star

/-- Membership in `almostPeriodicFunctions G` is almost periodicity. -/
@[simp]
theorem mem_almostPeriodicFunctions_iff {f : G →ᵇ ℂ} :
    f ∈ almostPeriodicFunctions G ↔ IsAlmostPeriodic f :=
  Iff.rfl

/-- The star subalgebra of almost periodic functions is closed. -/
theorem isClosed_almostPeriodicFunctions :
    IsClosed (almostPeriodicFunctions G : Set (G →ᵇ ℂ)) := by
  simpa [almostPeriodicFunctions] using isClosed_setOf_isAlmostPeriodic (G := G)

end BoundedContinuousFunction
