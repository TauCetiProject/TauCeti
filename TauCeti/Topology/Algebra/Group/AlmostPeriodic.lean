/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import TauCeti.Topology.Algebra.Group.UCB.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.Algebra.Ring.TotallyBounded
import TauCeti.Topology.UniformSpace.Cauchy

/-!
# Almost periodic functions

A bounded continuous function `f` on a topological group is *almost periodic* when its left
translates `y ↦ f (x⁻¹ * y)` form a totally bounded set for the supremum norm. Equivalently, for
every `ε > 0` there are finitely many translates of `f` such that every translate is uniformly
`ε`-close to one of them.

As `x` runs over a group, so does `x⁻¹`, so the left translates of `f` are the functions
`y ↦ f (x * y)`. The definition uses this form, which makes sense for any separately continuous
multiplication, and `BoundedContinuousFunction.isAlmostPeriodic_iff_totallyBounded_inv` gives the
form with inverses.

Scalar-valued almost periodic functions form a closed star subalgebra of the bounded continuous
functions, invariant under left and right translation. Over `ℂ` it is therefore a commutative
C⋆-algebra, and its character space is the Bohr compactification of the group. Precomposition with
a continuous homomorphism preserves almost periodicity. On a compact group every continuous
function is almost periodic, so continuous functions on compact groups pull back to almost
periodic functions.

## Main definitions

* `BoundedContinuousFunction.IsAlmostPeriodic f`: the translates of `f` form a totally bounded set.
* `BoundedContinuousFunction.almostPeriodicFunctions 𝕜 M`: the almost periodic functions
  `M →ᵇ 𝕜`, as a star subalgebra.

## Main results

* `BoundedContinuousFunction.isAlmostPeriodic_iff_exists_finite`: the description by finitely many
  translates.
* `BoundedContinuousFunction.isAlmostPeriodic_iff_isCompact_closure`: for values in a complete
  space, `f` is almost periodic exactly when its translates have compact closure.
* `BoundedContinuousFunction.isClosed_almostPeriodicFunctions`: uniform limits of almost periodic
  functions are almost periodic.
* `BoundedContinuousFunction.IsAlmostPeriodic.compContinuous_mulLeft`,
  `BoundedContinuousFunction.IsAlmostPeriodic.compContinuous_mulRight`,
  `BoundedContinuousFunction.IsAlmostPeriodic.compContinuous_ofClass`: invariance under
  translations and under precomposition with continuous homomorphisms.
* `BoundedContinuousFunction.IsAlmostPeriodic.continuous_compContinuous_mulLeft`: the translates
  of an almost periodic function depend continuously, in supremum norm, on the translating element.
* `BoundedContinuousFunction.isAlmostPeriodic_of_compactSpace`,
  `BoundedContinuousFunction.almostPeriodicFunctions_eq_top`: every continuous function on a
  compact group is almost periodic.
* `BoundedContinuousFunction.isAlmostPeriodic_of_forall_mem`: a function whose translates lie in a
  finite-dimensional space is almost periodic.

All results have additive versions, for `BoundedContinuousFunction.IsAddAlmostPeriodic`.

## References

* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley 1989.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise

namespace BoundedContinuousFunction

section Mul

variable {M β γ : Type*} [Mul M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  [PseudoMetricSpace β] [PseudoMetricSpace γ] {f : M →ᵇ β}

/-- A bounded continuous function `f` is almost periodic when its translates `y ↦ f (x * y)` form
a totally bounded set for the supremum distance. On a group these are the left translates of `f`,
see `BoundedContinuousFunction.isAlmostPeriodic_iff_totallyBounded_inv`. -/
@[to_additive IsAddAlmostPeriodic
  /-- A bounded continuous function `f` is almost periodic when its translates `y ↦ f (x + y)` form
  a totally bounded set for the supremum distance. On an additive group these are the left
  translates of `f`, see
  `BoundedContinuousFunction.isAddAlmostPeriodic_iff_totallyBounded_neg`. -/]
def IsAlmostPeriodic (f : M →ᵇ β) : Prop :=
  TotallyBounded (range fun x : M => f.compContinuous (ContinuousMap.mulLeft x))

/-- The defining condition of almost periodicity. -/
@[to_additive isAddAlmostPeriodic_iff_totallyBounded
  /-- The defining condition of almost periodicity. -/]
theorem isAlmostPeriodic_iff_totallyBounded :
    f.IsAlmostPeriodic ↔
      TotallyBounded (range fun x : M => f.compContinuous (ContinuousMap.mulLeft x)) :=
  Iff.rfl

/-- A bounded continuous function with values in a complete space is almost periodic exactly when
the set of its translates has compact closure. -/
@[to_additive isAddAlmostPeriodic_iff_isCompact_closure
  /-- A bounded continuous function with values in a complete space is almost periodic exactly when
  the set of its translates has compact closure. -/]
theorem isAlmostPeriodic_iff_isCompact_closure [CompleteSpace β] :
    f.IsAlmostPeriodic ↔
      IsCompact (closure (range fun x : M => f.compContinuous (ContinuousMap.mulLeft x))) :=
  ⟨fun h => h.closure.isCompact_of_isClosed isClosed_closure,
    fun h => h.totallyBounded.subset subset_closure⟩

/-- A bounded continuous function is almost periodic exactly when, for every `ε > 0`, each of its
translates is uniformly `ε`-close to one of finitely many translates. -/
@[to_additive isAddAlmostPeriodic_iff_exists_finite
  /-- A bounded continuous function is almost periodic exactly when, for every `ε > 0`, each of its
  translates is uniformly `ε`-close to one of finitely many translates. -/]
theorem isAlmostPeriodic_iff_exists_finite :
    f.IsAlmostPeriodic ↔ ∀ ε > 0, ∃ s : Set M, s.Finite ∧
      ∀ x, ∃ a ∈ s, ∀ y, dist (f (x * y)) (f (a * y)) < ε := by
  rw [isAlmostPeriodic_iff_totallyBounded]
  refine ⟨fun h ε hε => ?_, fun h => Metric.totallyBounded_iff.2 fun ε hε => ?_⟩
  · have hnet := Metric.finite_approx_of_totallyBounded h ε hε
    rw [← image_univ, exists_subset_image_finite_and] at hnet
    obtain ⟨s, -, hs, hcover⟩ := hnet
    refine ⟨s, hs, fun x => ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem _ (mem_univ x)))
    exact ⟨a, ha, fun y => (dist_coe_le_dist y).trans_lt hxa⟩
  · obtain ⟨s, hs, hnet⟩ := h (ε / 2) (half_pos hε)
    refine ⟨_, hs.image fun a => f.compContinuous (ContinuousMap.mulLeft a), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hxa⟩ := hnet x
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ ha,
      ((dist_le (half_pos hε).le).2 fun y => (hxa y).le).trans_lt (half_lt_self hε)⟩

/-- Constant functions are almost periodic. -/
@[to_additive (attr := simp) isAddAlmostPeriodic_const
  /-- Constant functions are almost periodic. -/]
theorem isAlmostPeriodic_const (c : β) : (const M c).IsAlmostPeriodic :=
  (totallyBounded_singleton (const M c)).subset (by rintro _ ⟨x, rfl⟩; rfl)

/-- Postcomposition with a Lipschitz map preserves almost periodicity. -/
@[to_additive /-- Postcomposition with a Lipschitz map preserves almost periodicity. -/]
theorem IsAlmostPeriodic.comp (hf : f.IsAlmostPeriodic) {G : β → γ} {C : ℝ≥0}
    (hG : LipschitzWith C G) : (f.comp G hG).IsAlmostPeriodic :=
  (hf.image (uniformContinuous_comp hG)).subset
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, mem_range_self x, rfl⟩)

/-- Precomposition with a continuous homomorphism preserves almost periodicity. -/
@[to_additive
  /-- Precomposition with a continuous additive homomorphism preserves almost periodicity. -/]
theorem IsAlmostPeriodic.compContinuous_ofClass {N F : Type*} [Mul N] [TopologicalSpace N]
    [SeparatelyContinuousMul N] [FunLike F N M] [MulHomClass F N M] [ContinuousMapClass F N M]
    (hf : f.IsAlmostPeriodic) (φ : F) :
    (f.compContinuous (ContinuousMap.ofClass φ)).IsAlmostPeriodic := by
  refine (hf.image (lipschitz_compContinuous (ContinuousMap.ofClass φ)).uniformContinuous).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mem_range_self (φ x), by ext y; simp⟩

/-- A uniform limit of almost periodic functions is almost periodic. -/
@[to_additive isClosed_setOf_isAddAlmostPeriodic
  /-- A uniform limit of almost periodic functions is almost periodic. -/]
theorem isClosed_setOf_isAlmostPeriodic : IsClosed {f : M →ᵇ β | f.IsAlmostPeriodic} := by
  refine isClosed_of_closure_subset fun f hf =>
    TauCeti.totallyBounded_of_forall_exists_totallyBounded fun V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
  refine ⟨_, hg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mem_range_self x, hεV <|
    ((lipschitz_compContinuous (ContinuousMap.mulLeft x)).dist_le_mul f g).trans_lt
      (by simpa using hfg)⟩

/-- The translates `y ↦ f (x * y)` of an almost periodic function `f` depend continuously on `x`,
for the supremum distance. -/
@[to_additive
  /-- The translates `y ↦ f (x + y)` of an almost periodic function `f` depend continuously on `x`,
  for the supremum distance. -/]
theorem IsAlmostPeriodic.continuous_compContinuous_mulLeft (hf : f.IsAlmostPeriodic) :
    Continuous fun x : M => f.compContinuous (ContinuousMap.mulLeft x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s, hs, hnet⟩ := isAlmostPeriodic_iff_exists_finite.1 hf (ε / 3) (by positivity)
  -- For `x` near `x₀`, a translate in the finite net that is close to the translate by `x` is also
  -- close to the translate by `x₀`: otherwise it differs from the latter at some point `y`, hence
  -- also from the translates by all `x` near `x₀`.
  have key : ∀ᶠ x in 𝓝 x₀, ∀ a ∈ s, (∀ y, dist (f (x * y)) (f (a * y)) < ε / 3) →
      ∀ y, dist (f (x₀ * y)) (f (a * y)) ≤ ε / 3 := by
    refine hs.eventually_all.2 fun a _ => ?_
    by_cases h : ∀ y, dist (f (x₀ * y)) (f (a * y)) ≤ ε / 3
    · exact .of_forall fun _ _ => h
    · obtain ⟨y, hy⟩ := not_forall.1 h
      have hc : Continuous fun x => dist (f (x * y)) (f (a * y)) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hy))] with x hx hxa
      exact absurd (hxa y) hx.not_gt
  filter_upwards [key] with x hx
  obtain ⟨a, ha, hxa⟩ := hnet x
  refine lt_of_le_of_lt ((dist_le (C := ε / 3 + ε / 3) (by positivity)).2 fun y => ?_)
    (by linarith)
  exact (dist_triangle_right _ _ _).trans (add_le_add (hxa y).le (hx a ha hxa y))

end Mul

section Semigroup

variable {M β : Type*} [Semigroup M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  [PseudoMetricSpace β] {f : M →ᵇ β}

/-- A left translate `y ↦ f (a * y)` of an almost periodic function is almost periodic. -/
@[to_additive
  /-- A left translate `y ↦ f (a + y)` of an almost periodic function is almost periodic. -/]
theorem IsAlmostPeriodic.compContinuous_mulLeft (hf : f.IsAlmostPeriodic) (a : M) :
    (f.compContinuous (ContinuousMap.mulLeft a)).IsAlmostPeriodic := by
  refine hf.subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨a * x, by ext y; simp [mul_assoc]⟩

/-- A right translate `y ↦ f (y * a)` of an almost periodic function is almost periodic. -/
@[to_additive
  /-- A right translate `y ↦ f (y + a)` of an almost periodic function is almost periodic. -/]
theorem IsAlmostPeriodic.compContinuous_mulRight (hf : f.IsAlmostPeriodic) (a : M) :
    (f.compContinuous (ContinuousMap.mulRight a)).IsAlmostPeriodic := by
  refine (hf.image (lipschitz_compContinuous (ContinuousMap.mulRight a)).uniformContinuous).subset
    ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mem_range_self x, by ext y; simp [mul_assoc]⟩

end Semigroup

section Compact

variable {M β : Type*} [Mul M] [TopologicalSpace M] [ContinuousMul M] [CompactSpace M]
  [PseudoMetricSpace β]

/-- On a compact group, or more generally a compact space with a jointly continuous
multiplication, every continuous function is almost periodic. -/
@[to_additive (attr := simp) isAddAlmostPeriodic_of_compactSpace
  /-- On a compact additive group, or more generally a compact space with a jointly continuous
  addition, every continuous function is almost periodic. -/]
theorem isAlmostPeriodic_of_compactSpace (f : M →ᵇ β) : f.IsAlmostPeriodic := by
  -- By compactness the translates of `f` depend continuously on the translating element.
  let F : C(M, C(M, β)) := (f.toContinuousMap.comp ⟨fun p : M × M => p.1 * p.2, by fun_prop⟩).curry
  exact (isCompact_range ((ContinuousMap.isometryEquivBoundedOfCompact M β).continuous.comp
    F.continuous)).totallyBounded

end Compact

section Group

variable {G β : Type*} [Group G] [TopologicalSpace G]

/-- A bounded continuous function on a group is almost periodic exactly when its left translates
`y ↦ f (x⁻¹ * y)` form a totally bounded set. -/
@[to_additive isAddAlmostPeriodic_iff_totallyBounded_neg
  /-- A bounded continuous function on an additive group is almost periodic exactly when its left
  translates `y ↦ f (-x + y)` form a totally bounded set. -/]
theorem isAlmostPeriodic_iff_totallyBounded_inv [SeparatelyContinuousMul G] [PseudoMetricSpace β]
    {f : G →ᵇ β} :
    f.IsAlmostPeriodic ↔
      TotallyBounded (range fun x : G => f.compContinuous (ContinuousMap.mulLeft x⁻¹)) := by
  rw [isAlmostPeriodic_iff_totallyBounded, ← (Equiv.inv G).surjective.range_comp]
  simp only [Function.comp_def, Equiv.inv_apply]

/-- An almost periodic function is uniformly continuous under small left multiplication. -/
@[to_additive (dont_translate := β) IsAddAlmostPeriodic.mem_addUcbSubalgebra
  /-- An almost periodic function is uniformly continuous under small left addition. -/]
theorem IsAlmostPeriodic.mem_ucbSubalgebra [IsTopologicalGroup G] [NormedField β] {f : G →ᵇ β}
    (hf : f.IsAlmostPeriodic) : f ∈ TauCeti.ucbSubalgebra β G := by
  have hone : f.compContinuous (ContinuousMap.mulLeft 1) = f := by ext; simp
  rw [TauCeti.mem_ucbSubalgebra_iff_tendsto]
  simpa only [hone] using hf.continuous_compContinuous_mulLeft.tendsto 1

end Group

section Algebraic

variable {𝕜 M E : Type*}

/-- Totally bounded families in a topological ring have a totally bounded product. Stated for a
general ring, so that `to_additive` leaves the multiplication of functions alone. -/
-- It is applied to the translates of `f` and `g`, whose products are the translates of `f * g` by
-- definition of the pointwise product.
private theorem totallyBounded_range_mul {ι R : Type*} [NonUnitalNonAssocRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] {F F' : ι → R} (hF : TotallyBounded (range F))
    (hF' : TotallyBounded (range F')) : TotallyBounded (range fun i => F i * F' i) :=
  (hF.mul_of_isTopologicalRing hF').subset <|
    range_subset_iff.2 fun i => mul_mem_mul (mem_range_self i) (mem_range_self i)

/-- The product of two almost periodic functions is almost periodic. -/
theorem IsAlmostPeriodic.mul [Mul M] [TopologicalSpace M] [SeparatelyContinuousMul M]
    [NonUnitalSeminormedRing E] {f g : M →ᵇ E} (hf : f.IsAlmostPeriodic)
    (hg : g.IsAlmostPeriodic) : (f * g).IsAlmostPeriodic :=
  totallyBounded_range_mul hf hg

/-- The product of two almost periodic functions is almost periodic. -/
theorem IsAddAlmostPeriodic.mul [Add M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
    [NonUnitalSeminormedRing E] {f g : M →ᵇ E} (hf : f.IsAddAlmostPeriodic)
    (hg : g.IsAddAlmostPeriodic) : (f * g).IsAddAlmostPeriodic :=
  totallyBounded_range_mul hf hg

variable [Mul M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- The sum of two almost periodic functions is almost periodic. -/
@[to_additive (dont_translate := E) /-- The sum of two almost periodic functions is almost
periodic. -/]
theorem IsAlmostPeriodic.add [SeminormedAddCommGroup E] {f g : M →ᵇ E}
    (hf : f.IsAlmostPeriodic) (hg : g.IsAlmostPeriodic) : (f + g).IsAlmostPeriodic := by
  refine ((hf.prod hg).image uniformContinuous_add).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(_, _), ⟨mem_range_self x, mem_range_self x⟩, (add_compContinuous _ _ _).symm⟩

/-- The pointwise star of an almost periodic function is almost periodic. -/
@[to_additive (dont_translate := E) /-- The pointwise star of an almost periodic function is almost
periodic. -/]
theorem IsAlmostPeriodic.star [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    {f : M →ᵇ E} (hf : f.IsAlmostPeriodic) : (star f).IsAlmostPeriodic :=
  hf.comp starNormedAddGroupHom.lipschitzWith

/-- A bounded continuous function whose translates all lie in one finite-dimensional space of
functions is almost periodic. This applies to the matrix coefficients of bounded finite-dimensional
representations. -/
@[to_additive (dont_translate := 𝕜 E) isAddAlmostPeriodic_of_forall_mem
  /-- A bounded continuous function whose translates all lie in one finite-dimensional space of
  functions is almost periodic. This applies to the matrix coefficients of bounded
  finite-dimensional representations. -/]
theorem isAlmostPeriodic_of_forall_mem [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : M →ᵇ E} (V : Submodule 𝕜 (M →ᵇ E))
    [FiniteDimensional 𝕜 V] (hV : ∀ x, f.compContinuous (ContinuousMap.mulLeft x) ∈ V) :
    f.IsAlmostPeriodic := by
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  refine ((isCompact_closedBall (0 : V) ‖f‖).image continuous_subtypeVal).totallyBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, hV x⟩, mem_closedBall_zero_iff.2 (norm_compContinuous_le f _), rfl⟩

/-- A bounded multiplicative function, such as a unitary character, is almost periodic: its
translates are scalar multiples of it. -/
@[to_additive (dont_translate := 𝕜) isAddAlmostPeriodic_of_map_add
  /-- A bounded function that turns addition into multiplication, such as a unitary additive
  character, is almost periodic: its translates are scalar multiples of it. -/]
theorem isAlmostPeriodic_of_map_mul [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    {f : M →ᵇ 𝕜} (hf : ∀ x y, f (x * y) = f x * f y) : f.IsAlmostPeriodic :=
  isAlmostPeriodic_of_forall_mem (𝕜 := 𝕜) (𝕜 ∙ f) fun x =>
    Submodule.mem_span_singleton.2 ⟨f x, by ext y; simp [hf]⟩

variable [NormedField 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]

variable (𝕜 M) in
/-- The almost periodic functions with values in `𝕜`, as a star subalgebra of the bounded
continuous functions. -/
@[to_additive (dont_translate := 𝕜) addAlmostPeriodicFunctions
  /-- The almost periodic functions with values in `𝕜`, as a star subalgebra of the bounded
  continuous functions. -/]
def almostPeriodicFunctions : StarSubalgebra 𝕜 (M →ᵇ 𝕜) where
  carrier := {f | f.IsAlmostPeriodic}
  mul_mem' := totallyBounded_range_mul
  add_mem' := IsAlmostPeriodic.add
  algebraMap_mem' := isAlmostPeriodic_const
  star_mem' := IsAlmostPeriodic.star

/-- Membership in `almostPeriodicFunctions 𝕜 M` is almost periodicity. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) mem_addAlmostPeriodicFunctions
  /-- Membership in `addAlmostPeriodicFunctions 𝕜 M` is almost periodicity. -/]
theorem mem_almostPeriodicFunctions {f : M →ᵇ 𝕜} :
    f ∈ almostPeriodicFunctions 𝕜 M ↔ f.IsAlmostPeriodic :=
  Iff.rfl

/-- The almost periodic functions are closed under uniform limits. As an instance, this makes
`almostPeriodicFunctions ℂ M` a commutative C⋆-algebra. -/
@[to_additive (dont_translate := 𝕜) isClosed_addAlmostPeriodicFunctions
  /-- The almost periodic functions are closed under uniform limits. As an instance, this makes
  `addAlmostPeriodicFunctions ℂ M` a commutative C⋆-algebra. -/]
instance isClosed_almostPeriodicFunctions :
    IsClosed (almostPeriodicFunctions 𝕜 M : Set (M →ᵇ 𝕜)) :=
  isClosed_setOf_isAlmostPeriodic

/-- On a compact group every continuous function is almost periodic. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) addAlmostPeriodicFunctions_eq_top
  /-- On a compact additive group every continuous function is almost periodic. -/]
theorem almostPeriodicFunctions_eq_top {G : Type*} [Mul G] [TopologicalSpace G] [ContinuousMul G]
    [CompactSpace G] : almostPeriodicFunctions 𝕜 G = ⊤ := by
  ext f
  simp

end Algebraic

end BoundedContinuousFunction
