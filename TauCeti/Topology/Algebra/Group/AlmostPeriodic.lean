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
# Almost periodic functions on groups with continuous multiplication

A bounded continuous complex-valued function `f` on a group with continuous multiplication `G`
(in particular a topological group) is almost periodic when its left translates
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
  homomorphism of topological groups.
-/

public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The left translate of `f` by `x`, `(L_x f) y = f (x⁻¹ * y)`. -/
@[expose] noncomputable def leftTranslate (x : G) (f : G →ᵇ ℂ) : G →ᵇ ℂ :=
  f.compContinuous ⟨fun y ↦ x⁻¹ * y, by fun_prop⟩

/-- The right translate of `f` by `x`, `(R_x f) y = f (y * x)`. -/
@[expose] noncomputable def rightTranslate (x : G) (f : G →ᵇ ℂ) : G →ᵇ ℂ :=
  f.compContinuous ⟨fun y ↦ y * x, by fun_prop⟩

@[simp]
theorem leftTranslate_apply (x : G) (f : G →ᵇ ℂ) (y : G) :
    leftTranslate x f y = f (x⁻¹ * y) :=
  rfl

@[simp]
theorem rightTranslate_apply (x : G) (f : G →ᵇ ℂ) (y : G) :
    rightTranslate x f y = f (y * x) :=
  rfl

private theorem leftTranslate_add (x : G) (f g : G →ᵇ ℂ) :
    leftTranslate x (f + g) = leftTranslate x f + leftTranslate x g := by
  ext y
  simp [leftTranslate_apply]

private theorem leftTranslate_mul (x : G) (f g : G →ᵇ ℂ) :
    leftTranslate x (f * g) = leftTranslate x f * leftTranslate x g := by
  ext y
  simp [leftTranslate_apply]

private theorem leftTranslate_smul (x : G) (c : ℂ) (f : G →ᵇ ℂ) :
    leftTranslate x (c • f) = c • leftTranslate x f := by
  ext y
  simp [leftTranslate_apply]

private theorem leftTranslate_star (x : G) (f : G →ᵇ ℂ) :
    leftTranslate x (star f) = star (leftTranslate x f) := by
  ext y
  simp [leftTranslate_apply]

/-- A bounded continuous function is almost periodic when its left-translate range is totally
bounded in the supremum metric. -/
def IsAlmostPeriodic (f : G →ᵇ ℂ) : Prop :=
  TotallyBounded (Set.range fun x : G ↦ leftTranslate x f)

/-- A bounded continuous function is almost periodic iff the closure of its left-translate range
is compact. -/
theorem isAlmostPeriodic_iff_isCompact_closure {f : G →ᵇ ℂ} :
    IsAlmostPeriodic f ↔
      IsCompact (closure (Set.range fun x : G ↦ leftTranslate x f)) := by
  constructor
  · intro hf
    exact hf.closure.isCompact_of_isClosed isClosed_closure
  · intro hf
    exact hf.totallyBounded.subset subset_closure

/-- Constant bounded continuous functions are almost periodic. -/
@[simp]
theorem isAlmostPeriodic_const (c : ℂ) :
    IsAlmostPeriodic (BoundedContinuousFunction.const G c) := by
  rw [IsAlmostPeriodic]
  have hrange :
      Set.range (fun x : G ↦ leftTranslate x (BoundedContinuousFunction.const G c)) =
        {BoundedContinuousFunction.const G c} := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      ext y
      simp [leftTranslate_apply]
    · intro hf
      rw [Set.mem_singleton_iff] at hf
      subst f
      exact ⟨1, by ext y; simp [leftTranslate_apply]⟩
  rw [hrange]
  exact (Set.finite_singleton _).totallyBounded

private theorem dist_leftTranslate_leftTranslate (x : G) (f g : G →ᵇ ℂ) :
    dist (leftTranslate x f) (leftTranslate x g) = dist f g := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro y
    simpa only [leftTranslate_apply] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (x⁻¹ * y))
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro z
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := leftTranslate x f) (g := leftTranslate x g) (x * z)
    simpa [leftTranslate_apply] using h

/-- The set of almost periodic functions is closed in the supremum metric. -/
theorem isClosed_setOf_isAlmostPeriodic :
    IsClosed {f : G →ᵇ ℂ | IsAlmostPeriodic f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  change TotallyBounded (Set.range fun x : G ↦ leftTranslate x f)
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp hg) (ε / 2) (by positivity)
  refine ⟨t, ht_fin, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  have hcov := ht_cov (show leftTranslate x g ∈ Set.range (fun z : G ↦ leftTranslate z g) from
    ⟨x, rfl⟩)
  rw [Set.mem_iUnion₂] at hcov
  rcases hcov with ⟨z, hz_t, hz_ball⟩
  rw [Set.mem_iUnion₂]
  refine ⟨z, hz_t, ?_⟩
  rw [Metric.mem_ball] at hz_ball ⊢
  have hxy : dist (leftTranslate x f) (leftTranslate x g) < ε / 2 := by
    rw [dist_leftTranslate_leftTranslate]
    exact hfg
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

namespace IsAlmostPeriodic

/-- Almost periodic functions are closed under addition. -/
theorem add {f g : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (f + g) := by
  have hfK := (isAlmostPeriodic_iff_isCompact_closure.mp hf)
  have hgK := (isAlmostPeriodic_iff_isCompact_closure.mp hg)
  have hcompact :
      IsCompact ((fun p : (G →ᵇ ℂ) × (G →ᵇ ℂ) ↦ p.1 + p.2) ''
        (closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x f) ×ˢ
          closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x g))) :=
    (hfK.prod hgK).image continuous_add
  refine hcompact.totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(BoundedContinuousFunction.leftTranslate x f,
    BoundedContinuousFunction.leftTranslate x g),
    ⟨subset_closure ⟨x, rfl⟩, subset_closure ⟨x, rfl⟩⟩, ?_⟩
  exact (leftTranslate_add x f g).symm

/-- Almost periodic functions are closed under multiplication. -/
theorem mul {f g : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (f * g) := by
  have hfK := (isAlmostPeriodic_iff_isCompact_closure.mp hf)
  have hgK := (isAlmostPeriodic_iff_isCompact_closure.mp hg)
  have hcompact :
      IsCompact ((fun p : (G →ᵇ ℂ) × (G →ᵇ ℂ) ↦ p.1 * p.2) ''
        (closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x f) ×ˢ
          closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x g))) :=
    (hfK.prod hgK).image continuous_mul
  refine hcompact.totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(BoundedContinuousFunction.leftTranslate x f,
    BoundedContinuousFunction.leftTranslate x g),
    ⟨subset_closure ⟨x, rfl⟩, subset_closure ⟨x, rfl⟩⟩, ?_⟩
  exact (leftTranslate_mul x f g).symm

/-- Almost periodic functions are closed under scalar multiplication. -/
theorem smul (c : ℂ) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (c • f) := by
  have hfK := (isAlmostPeriodic_iff_isCompact_closure.mp hf)
  have hcompact :
      IsCompact ((fun g : G →ᵇ ℂ ↦ c • g) ''
        closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x f)) :=
    hfK.image (continuous_const_smul c)
  refine hcompact.totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨BoundedContinuousFunction.leftTranslate x f, subset_closure ⟨x, rfl⟩, ?_⟩
  exact (leftTranslate_smul x c f).symm

/-- Complex conjugation preserves almost periodicity. -/
theorem star {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (star f) := by
  have hfK := (isAlmostPeriodic_iff_isCompact_closure.mp hf)
  have hcompact : IsCompact
      ((fun g : G →ᵇ ℂ ↦ Star.star g) ''
        closure (Set.range fun x : G ↦ BoundedContinuousFunction.leftTranslate x f)) :=
    hfK.image (continuous_star : Continuous fun g : G →ᵇ ℂ ↦ Star.star g)
  refine hcompact.totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨BoundedContinuousFunction.leftTranslate x f, subset_closure ⟨x, rfl⟩, ?_⟩
  exact (leftTranslate_star x f).symm

/-- Left translation preserves almost periodicity. -/
theorem leftTranslate (x : G) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.leftTranslate x f) := by
  change TotallyBounded (Set.range fun z : G ↦ BoundedContinuousFunction.leftTranslate z f) at hf
  change TotallyBounded
    (Set.range fun y : G ↦ BoundedContinuousFunction.leftTranslate y
      (BoundedContinuousFunction.leftTranslate x f))
  have hrange :
      Set.range (fun y : G ↦ BoundedContinuousFunction.leftTranslate y
        (BoundedContinuousFunction.leftTranslate x f)) =
        Set.range (fun z : G ↦ BoundedContinuousFunction.leftTranslate z f) := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y * x, ?_⟩
      ext z
      simp [leftTranslate_apply, mul_assoc]
    · rintro ⟨z, rfl⟩
      refine ⟨z * x⁻¹, ?_⟩
      ext w
      simp [leftTranslate_apply, mul_assoc]
  rw [hrange]
  exact hf

/-- Right translation preserves almost periodicity. -/
theorem rightTranslate (x : G) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (BoundedContinuousFunction.rightTranslate x f) := by
  unfold IsAlmostPeriodic at hf ⊢
  have hrange :
      Set.range (fun y : G ↦ BoundedContinuousFunction.leftTranslate y
        (BoundedContinuousFunction.rightTranslate x f)) =
        BoundedContinuousFunction.rightTranslate x ''
          Set.range (fun z : G ↦ BoundedContinuousFunction.leftTranslate z f) := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨BoundedContinuousFunction.leftTranslate y f, ⟨y, rfl⟩, ?_⟩
      ext z
      simp [leftTranslate_apply, rightTranslate_apply, mul_assoc]
    · rintro ⟨g, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by ext z; simp [leftTranslate_apply, rightTranslate_apply, mul_assoc]⟩
  rw [hrange]
  have huc : UniformContinuous
      (fun g : G →ᵇ ℂ ↦ BoundedContinuousFunction.rightTranslate x g) :=
    (BoundedContinuousFunction.lipschitz_compContinuous
      (g := (⟨fun z : G ↦ z * x, by fun_prop⟩ : C(G, G)))).uniformContinuous
  exact hf.image huc

/-- Pulling back an almost periodic function along a continuous homomorphism of topological
groups preserves almost periodicity. -/
theorem comp {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (φ : H →* G) (hφ : Continuous φ) {f : G →ᵇ ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (f.compContinuous ⟨φ, hφ⟩) := by
  unfold IsAlmostPeriodic at hf ⊢
  have hrange :
      Set.range (fun h : H ↦ BoundedContinuousFunction.leftTranslate h
        (f.compContinuous ⟨φ, hφ⟩)) ⊆
        (fun g : G →ᵇ ℂ ↦ g.compContinuous ⟨φ, hφ⟩) ''
          Set.range (fun x : G ↦ BoundedContinuousFunction.leftTranslate x f) := by
    rintro _ ⟨h, rfl⟩
    refine ⟨BoundedContinuousFunction.leftTranslate (φ h) f, ⟨φ h, rfl⟩, ?_⟩
    ext y
    simp [leftTranslate_apply, map_inv]
  have huc : UniformContinuous (fun g : G →ᵇ ℂ ↦ g.compContinuous ⟨φ, hφ⟩) :=
    (BoundedContinuousFunction.lipschitz_compContinuous
      (g := (⟨φ, hφ⟩ : C(H, G)))).uniformContinuous
  exact (hf.image huc).subset hrange

end IsAlmostPeriodic

/-- The star subalgebra of almost periodic bounded continuous functions on a group with continuous
multiplication. -/
noncomputable def almostPeriodicFunctions (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousMul G] :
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

@[simp]
theorem mem_almostPeriodicFunctions_iff {f : G →ᵇ ℂ} :
    f ∈ almostPeriodicFunctions (G := G) ↔ IsAlmostPeriodic f :=
  Iff.rfl

/-- The star subalgebra of almost periodic functions is closed. -/
theorem isClosed_almostPeriodicFunctions :
    IsClosed (almostPeriodicFunctions (G := G) : Set (G →ᵇ ℂ)) := by
  simpa [almostPeriodicFunctions] using isClosed_setOf_isAlmostPeriodic (G := G)

/-- Left translation preserves membership in `almostPeriodicFunctions`. -/
theorem leftTranslate_mem_almostPeriodicFunctions (x : G) {f : G →ᵇ ℂ}
    (hf : f ∈ almostPeriodicFunctions (G := G)) :
    leftTranslate x f ∈ almostPeriodicFunctions (G := G) :=
  (mem_almostPeriodicFunctions_iff.mp hf).leftTranslate x

/-- Right translation preserves membership in `almostPeriodicFunctions`. -/
theorem rightTranslate_mem_almostPeriodicFunctions (x : G) {f : G →ᵇ ℂ}
    (hf : f ∈ almostPeriodicFunctions (G := G)) :
    rightTranslate x f ∈ almostPeriodicFunctions (G := G) :=
  (mem_almostPeriodicFunctions_iff.mp hf).rightTranslate x

/-- Pullback along a continuous homomorphism preserves membership in `almostPeriodicFunctions`. -/
theorem comp_mem_almostPeriodicFunctions {H : Type*} [Group H] [TopologicalSpace H]
    [ContinuousMul H] (φ : H →* G) (hφ : Continuous φ) {f : G →ᵇ ℂ}
    (hf : f ∈ almostPeriodicFunctions (G := G)) :
    f.compContinuous ⟨φ, hφ⟩ ∈ almostPeriodicFunctions (G := H) :=
  (mem_almostPeriodicFunctions_iff.mp hf).comp φ hφ

end BoundedContinuousFunction
