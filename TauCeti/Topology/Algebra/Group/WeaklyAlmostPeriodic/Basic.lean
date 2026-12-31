/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Star

/-!
# Weakly almost periodic functions

A bounded continuous function `f` on a topological group is *weakly almost periodic* when its left
translates `y ↦ f (x⁻¹ * y)` form a relatively compact set for the weak topology of the Banach
space of bounded continuous functions. Almost periodicity asks for relative compactness in the
supremum norm, so it is the stronger condition
(`BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_totallyBounded`).

As `x` runs over a group, so does `x⁻¹`, so the left translates of `f` are the functions
`y ↦ f (x * y)`. The definition uses this form, which makes sense for any separately continuous
multiplication, and `BoundedContinuousFunction.isWeaklyAlmostPeriodic_iff_inv` gives the form with
inverses.

By the Eberlein–Šmulian theorem, `f` is weakly almost periodic exactly when every sequence of
translates of `f` has a weakly convergent subsequence. This gives the stability properties proved
here: weakly almost periodic functions contain the constants and are closed under linear
combinations, complex conjugation, uniform limits, translations on either side and precomposition
with continuous homomorphisms.

Coefficients of unitary representations, and functions vanishing at infinity on a group, are weakly
almost periodic; see `TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.Eberlein` and
`TauCeti.Topology.Algebra.Group.WeaklyAlmostPeriodic.ZeroAtInfty`.

## Main definitions

* `BoundedContinuousFunction.IsWeaklyAlmostPeriodic f`: the translates of `f` form a relatively
  weakly compact set.

## Main results

* `BoundedContinuousFunction.isWeaklyAlmostPeriodic_iff_forall_exists_subseq`: the description by
  weakly convergent subsequences.
* `BoundedContinuousFunction.isWeaklyAlmostPeriodic_of_totallyBounded`: a function whose translates
  are totally bounded for the supremum norm is weakly almost periodic.
* `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.add`,
  `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.smul`,
  `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.star`,
  `BoundedContinuousFunction.isClosed_setOf_isWeaklyAlmostPeriodic`: stability under the linear
  operations, conjugation and uniform limits.
* `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.compContinuous_mulLeft`,
  `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.compContinuous_mulRight`,
  `BoundedContinuousFunction.IsWeaklyAlmostPeriodic.compContinuous_ofClass`: stability under
  translations and under precomposition with continuous homomorphisms.

All results have additive versions, for `BoundedContinuousFunction.IsAddWeaklyAlmostPeriodic`.

## References

* W. F. Eberlein, *Abstract ergodic theorems and weak almost periodic functions*, Trans. Amer.
  Math. Soc. **67** (1949), 217–240.
* R. B. Burckel, *Weakly Almost Periodic Functions on Semigroups*, Gordon and Breach, 1970.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley, 1989.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

section Mul

variable {M N 𝕜 : Type*} [RCLike 𝕜] [Mul M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  [Mul N] [TopologicalSpace N] [SeparatelyContinuousMul N] {f g : M →ᵇ 𝕜}

/-- A bounded continuous function `f` is weakly almost periodic when its translates
`y ↦ f (x * y)` form a relatively compact set for the weak topology of `M →ᵇ 𝕜`. On a group these
are the left translates of `f`, see
`BoundedContinuousFunction.isWeaklyAlmostPeriodic_iff_inv`. -/
@[to_additive (dont_translate := 𝕜) IsAddWeaklyAlmostPeriodic
  /-- A bounded continuous function `f` is weakly almost periodic when its translates
  `y ↦ f (x + y)` form a relatively compact set for the weak topology of `M →ᵇ 𝕜`. On an additive
  group these are the left translates of `f`, see
  `BoundedContinuousFunction.isAddWeaklyAlmostPeriodic_iff_neg`. -/]
def IsWeaklyAlmostPeriodic (f : M →ᵇ 𝕜) : Prop :=
  IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
    range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x)))

/-- The defining condition of weak almost periodicity. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_iff_isCompact_closure
  /-- The defining condition of weak almost periodicity. -/]
theorem isWeaklyAlmostPeriodic_iff_isCompact_closure :
    f.IsWeaklyAlmostPeriodic ↔ IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))) :=
  Iff.rfl

/-- A bounded continuous function is weakly almost periodic exactly when every sequence of its
translates has a weakly convergent subsequence. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_iff_forall_exists_subseq
  /-- A bounded continuous function is weakly almost periodic exactly when every sequence of its
  translates has a weakly convergent subsequence. -/]
theorem isWeaklyAlmostPeriodic_iff_forall_exists_subseq :
    f.IsWeaklyAlmostPeriodic ↔ ∀ x : ℕ → M, ∃ (g : M →ᵇ 𝕜) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 (M →ᵇ 𝕜) (f.compContinuous (ContinuousMap.mulLeft (x (σ n)))))
        atTop (𝓝 (toWeakSpace 𝕜 (M →ᵇ 𝕜) g)) := by
  rw [isWeaklyAlmostPeriodic_iff_isCompact_closure, TauCeti.isCompact_closure_toWeakSpace_iff]
  refine ⟨fun h x ↦ h _ fun n ↦ mem_range_self (x n), fun h u hu ↦ ?_⟩
  choose x hx using hu
  simpa only [hx] using h x

/-- A function whose translates form a totally bounded set for the supremum norm is weakly almost
periodic. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_of_totallyBounded
  /-- A function whose translates form a totally bounded set for the supremum norm is weakly almost
  periodic. -/]
theorem isWeaklyAlmostPeriodic_of_totallyBounded
    (hf : TotallyBounded (range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))) :
    f.IsWeaklyAlmostPeriodic :=
  ((hf.closure.isCompact_of_isClosed isClosed_closure).image
    (toWeakSpaceCLM 𝕜 (M →ᵇ 𝕜)).continuous).closure_of_subset (image_mono subset_closure)

/-- Let `T` be a bounded operator between spaces of bounded continuous functions. If every
translate of `g` is the image under `T` of a translate of a weakly almost periodic function `f`,
then `g` is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- Let `T` be a bounded operator between spaces of bounded continuous functions. If every
  translate of `g` is the image under `T` of a translate of a weakly almost periodic function `f`,
  then `g` is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.of_forall_exists_eq_apply (hf : f.IsWeaklyAlmostPeriodic)
    (T : (M →ᵇ 𝕜) →L[𝕜] (N →ᵇ 𝕜)) {g : N →ᵇ 𝕜}
    (h : ∀ y, ∃ x, g.compContinuous (ContinuousMap.mulLeft y) =
      T (f.compContinuous (ContinuousMap.mulLeft x))) : g.IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun y ↦ ?_
  choose x hx using h
  obtain ⟨k, σ, hσ, hlim⟩ := isWeaklyAlmostPeriodic_iff_forall_exists_subseq.1 hf (x ∘ y)
  exact ⟨T k, σ, hσ, by
    simpa only [hx, Function.comp_apply] using T.tendsto_toWeakSpace_comp hlim⟩

/-- Constant functions are weakly almost periodic. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_const
  /-- Constant functions are weakly almost periodic. -/]
theorem isWeaklyAlmostPeriodic_const (c : 𝕜) : (const M c).IsWeaklyAlmostPeriodic :=
  isWeaklyAlmostPeriodic_of_totallyBounded <|
    (totallyBounded_singleton (const M c)).subset (by rintro _ ⟨x, rfl⟩; ext; simp)

/-- The zero function is weakly almost periodic. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_zero
  /-- The zero function is weakly almost periodic. -/]
theorem isWeaklyAlmostPeriodic_zero : (0 : M →ᵇ 𝕜).IsWeaklyAlmostPeriodic := by
  have h : (0 : M →ᵇ 𝕜) = const M 0 := by ext; simp
  exact h ▸ isWeaklyAlmostPeriodic_const 0

/-- The constant function `1` is weakly almost periodic. -/
@[simp]
theorem isWeaklyAlmostPeriodic_one : (1 : M →ᵇ 𝕜).IsWeaklyAlmostPeriodic := by
  have h : (1 : M →ᵇ 𝕜) = const M 1 := by ext; simp
  exact h ▸ isWeaklyAlmostPeriodic_const 1

-- Stated separately because `@[to_additive]` would translate the function `1 : M →ᵇ 𝕜` to `0`.
/-- The constant function `1` is weakly almost periodic. -/
@[simp]
theorem isAddWeaklyAlmostPeriodic_one {A : Type*} [Add A] [TopologicalSpace A]
    [SeparatelyContinuousAdd A] : (1 : A →ᵇ 𝕜).IsAddWeaklyAlmostPeriodic := by
  have h : (1 : A →ᵇ 𝕜) = const A 1 := by ext; simp
  exact h ▸ isAddWeaklyAlmostPeriodic_const 1

/-- The sum of two weakly almost periodic functions is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- The sum of two weakly almost periodic functions is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.add (hf : f.IsWeaklyAlmostPeriodic)
    (hg : g.IsWeaklyAlmostPeriodic) : (f + g).IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun x ↦ ?_
  obtain ⟨f', σ, hσ, hf'⟩ := isWeaklyAlmostPeriodic_iff_forall_exists_subseq.1 hf x
  obtain ⟨g', τ, hτ, hg'⟩ := isWeaklyAlmostPeriodic_iff_forall_exists_subseq.1 hg (x ∘ σ)
  exact ⟨f' + g', σ ∘ τ, hσ.comp hτ, by
    simpa only [add_compContinuous, map_add, Function.comp_def] using
      (hf'.comp hτ.tendsto_atTop).add hg'⟩

/-- A scalar multiple of a weakly almost periodic function is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜) IsAddWeaklyAlmostPeriodic.smul
  /-- A scalar multiple of a weakly almost periodic function is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.smul (hf : f.IsWeaklyAlmostPeriodic) (c : 𝕜) :
    (c • f).IsWeaklyAlmostPeriodic :=
  hf.of_forall_exists_eq_apply (c • .id 𝕜 _) fun x ↦ ⟨x, by ext; simp⟩

/-- The negative of a weakly almost periodic function is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- The negative of a weakly almost periodic function is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.neg (hf : f.IsWeaklyAlmostPeriodic) :
    (-f).IsWeaklyAlmostPeriodic := by
  simpa using hf.smul (-1)

/-- A function is weakly almost periodic if and only if its negative is. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_neg_iff
  /-- A function is weakly almost periodic if and only if its negative is. -/]
theorem isWeaklyAlmostPeriodic_neg_iff :
    (-f).IsWeaklyAlmostPeriodic ↔ f.IsWeaklyAlmostPeriodic :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

/-- The difference of two weakly almost periodic functions is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- The difference of two weakly almost periodic functions is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.sub (hf : f.IsWeaklyAlmostPeriodic)
    (hg : g.IsWeaklyAlmostPeriodic) : (f - g).IsWeaklyAlmostPeriodic := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The pointwise conjugate of a weakly almost periodic function is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- The pointwise conjugate of a weakly almost periodic function is weakly almost periodic. -/]
theorem IsWeaklyAlmostPeriodic.star (hf : f.IsWeaklyAlmostPeriodic) :
    (star f).IsWeaklyAlmostPeriodic := by
  refine isWeaklyAlmostPeriodic_iff_forall_exists_subseq.2 fun x ↦ ?_
  obtain ⟨g, σ, hσ, hlim⟩ := isWeaklyAlmostPeriodic_iff_forall_exists_subseq.1 hf x
  have hstar (a : M) : (Star.star f).compContinuous (ContinuousMap.mulLeft a) =
      Star.star (f.compContinuous (ContinuousMap.mulLeft a)) := by ext; simp
  exact ⟨Star.star g, σ, hσ, by
    simpa only [hstar] using TauCeti.tendsto_toWeakSpace_star hlim⟩

/-- A function is weakly almost periodic if and only if its pointwise conjugate is. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_star_iff
  /-- A function is weakly almost periodic if and only if its pointwise conjugate is. -/]
theorem isWeaklyAlmostPeriodic_star_iff :
    (star f).IsWeaklyAlmostPeriodic ↔ f.IsWeaklyAlmostPeriodic :=
  ⟨fun h ↦ by simpa using h.star, .star⟩

/-- Precomposition with a continuous homomorphism preserves weak almost periodicity. -/
@[to_additive (dont_translate := 𝕜)
  /-- Precomposition with a continuous additive homomorphism preserves weak almost periodicity. -/]
theorem IsWeaklyAlmostPeriodic.compContinuous_ofClass {F : Type*} [FunLike F N M]
    [MulHomClass F N M] [ContinuousMapClass F N M] (hf : f.IsWeaklyAlmostPeriodic) (φ : F) :
    (f.compContinuous (ContinuousMap.ofClass φ)).IsWeaklyAlmostPeriodic :=
  hf.of_forall_exists_eq_apply (compContinuousCLM 𝕜 𝕜 (ContinuousMap.ofClass φ)) fun y ↦
    ⟨φ y, by ext; simp⟩

/-- A uniform limit of weakly almost periodic functions is weakly almost periodic. -/
@[to_additive (dont_translate := 𝕜) isClosed_setOf_isAddWeaklyAlmostPeriodic
  /-- A uniform limit of weakly almost periodic functions is weakly almost periodic. -/]
theorem isClosed_setOf_isWeaklyAlmostPeriodic :
    IsClosed {f : M →ᵇ 𝕜 | f.IsWeaklyAlmostPeriodic} := by
  refine isClosed_of_closure_subset fun f hf ↦
    TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf ε hε
  -- Every translate of `f` is within `ε` of the corresponding translate of `g`.
  refine ⟨toWeakSpace 𝕜 (M →ᵇ 𝕜) ⁻¹' closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
    range fun x : M ↦ g.compContinuous (ContinuousMap.mulLeft x)), ?_, ?_⟩
  · rwa [image_preimage_eq _ (toWeakSpace 𝕜 (M →ᵇ 𝕜)).surjective]
  · rintro _ ⟨x, rfl⟩
    refine ⟨g.compContinuous (ContinuousMap.mulLeft x),
      mem_preimage.2 (subset_closure (mem_image_of_mem _ (mem_range_self x))), ?_⟩
    rw [← dist_eq_norm]
    exact ((lipschitz_compContinuous (ContinuousMap.mulLeft x)).dist_le_mul f g).trans
      (by simpa using hfg.le)

end Mul

section Semigroup

variable {M 𝕜 : Type*} [RCLike 𝕜] [Semigroup M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  {f : M →ᵇ 𝕜}

/-- A left translate `y ↦ f (a * y)` of a weakly almost periodic function is weakly almost
periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- A left translate `y ↦ f (a + y)` of a weakly almost periodic function is weakly almost
  periodic. -/]
theorem IsWeaklyAlmostPeriodic.compContinuous_mulLeft (hf : f.IsWeaklyAlmostPeriodic) (a : M) :
    (f.compContinuous (ContinuousMap.mulLeft a)).IsWeaklyAlmostPeriodic :=
  hf.of_forall_exists_eq_apply (.id 𝕜 _) fun x ↦ ⟨a * x, by ext; simp [mul_assoc]⟩

/-- A right translate `y ↦ f (y * a)` of a weakly almost periodic function is weakly almost
periodic. -/
@[to_additive (dont_translate := 𝕜)
  /-- A right translate `y ↦ f (y + a)` of a weakly almost periodic function is weakly almost
  periodic. -/]
theorem IsWeaklyAlmostPeriodic.compContinuous_mulRight (hf : f.IsWeaklyAlmostPeriodic) (a : M) :
    (f.compContinuous (ContinuousMap.mulRight a)).IsWeaklyAlmostPeriodic :=
  hf.of_forall_exists_eq_apply (compContinuousCLM 𝕜 𝕜 (ContinuousMap.mulRight a)) fun x ↦
    ⟨x, by ext; simp [mul_assoc]⟩

end Semigroup

/-- A bounded continuous function on a group is weakly almost periodic exactly when its left
translates `y ↦ f (x⁻¹ * y)` form a relatively weakly compact set. -/
@[to_additive (dont_translate := 𝕜) isAddWeaklyAlmostPeriodic_iff_neg
  /-- A bounded continuous function on an additive group is weakly almost periodic exactly when its
  left translates `y ↦ f (-x + y)` form a relatively weakly compact set. -/]
theorem isWeaklyAlmostPeriodic_iff_inv {G 𝕜 : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {f : G →ᵇ 𝕜} :
    f.IsWeaklyAlmostPeriodic ↔ IsCompact (closure (toWeakSpace 𝕜 (G →ᵇ 𝕜) ''
      range fun x : G ↦ f.compContinuous (ContinuousMap.mulLeft x⁻¹))) := by
  rw [isWeaklyAlmostPeriodic_iff_isCompact_closure, ← (Equiv.inv G).surjective.range_comp]
  simp only [Function.comp_def, Equiv.inv_apply]

end BoundedContinuousFunction
