/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Normed.Order.PositiveLinearMap
public import TauCeti.MeasureTheory.Integral.AddContent
public import TauCeti.MeasureTheory.Measure.AddContent.Basic
public import TauCeti.Topology.ContinuousMap.Bounded.SimpleFunc

/-!
# Functionals on bounded functions and contents on all subsets

On a discrete space, applying a linear functional to characteristic functions gives a real-valued
content on all subsets. It is nonnegative when the functional is positive, and its total mass is
the functional's value at one.

Conversely, every nonnegative real content `ν` on all subsets of a discrete space `X` arises in
this way from exactly one positive linear functional on `X →ᵇ ℝ`. A finite-valued function `f` is
integrated by the finite sum `∑ c, c * ν {x | f x = c}`. These sums are bounded by `ν univ` times
the supremum norm, and finite-valued functions are uniformly dense among bounded functions, so the
integral extends uniquely by continuity. The extension is positive because it has norm at most its
value `ν univ` at the constant one. This is the correspondence between means and finitely additive
probabilities; neither side involves countable additivity.

We use Mathlib's bounded continuous characteristic functions, with a small API for clopen sets
that also applies without discreteness. The finite sums are
`MeasureTheory.AddContent.integralSimple`, the density of finite-valued functions is
`MeasureTheory.SimpleFunc.denseRange_toBoundedContinuousFunction`, and the extension is
`LinearMap.extendOfNorm`.

## Main definitions

* `LinearMap.toAddContent`: the real content `s ↦ m (indicator s)` of a linear functional `m`.
* `PositiveLinearMap.addContentEquiv`: positive linear functionals on bounded functions on a
  discrete space correspond to nonnegative real contents on all subsets.

## Main results

* `PositiveLinearMap.addContentEquiv_symm_apply_indicator`: the functional associated to a content
  `ν` takes the value `ν s` at the characteristic function of `s`.
* `LinearMap.toAddContent_comp_compContinuousₗ` and
  `PositiveLinearMap.addContentEquiv_symm_mapNonneg` (pointwise:
  `PositiveLinearMap.addContentEquiv_symm_mapNonneg_apply`): the correspondence is natural,
  precomposition with a map `r` of discrete spaces matching the pushforward of contents along `r`.
* `PositiveLinearMap.forall_apply_compContinuous_smul_iff_toAddContent_smul`: for a group action,
  a positive functional is invariant under translation of functions exactly when its content is
  invariant under translation of sets.
* `PositiveLinearMap.map_eq_zero_of_finite_support_of_indicator_singleton_eq`: on an infinite
  discrete space, a positive functional taking the same value at the characteristic functions of
  all points vanishes on finitely supported functions.

## References

* A. Garrido, *An introduction to amenable groups*, Theorem 1.15.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[simp]
theorem indicator_empty : indicator (∅ : Set X) isClopen_empty = 0 := by
  ext x
  simp

@[simp]
theorem indicator_univ : indicator (univ : Set X) isClopen_univ = 1 := by
  ext x
  simp

/-- Characteristic functions add on disjoint clopen sets. -/
theorem indicator_union {s t : Set X} (hs : IsClopen s) (ht : IsClopen t)
    (hst : Disjoint s t) : indicator (s ∪ t) (hs.union ht) = indicator s hs + indicator t ht := by
  ext x
  simp only [indicator_apply, Set.indicator_union_of_disjoint hst, add_apply]

/-- A characteristic function is pointwise nonnegative. -/
theorem indicator_nonneg (s : Set X) (hs : IsClopen s) : 0 ≤ indicator s hs := by
  intro x
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- Pullback of a characteristic function is the characteristic function of the preimage. -/
@[simp]
theorem indicator_compContinuous (s : Set X) (hs : IsClopen s) (f : C(Y, X)) :
    (indicator s hs).compContinuous f = indicator (f ⁻¹' s) (hs.preimage f.continuous) := by
  ext x
  by_cases hx : f x ∈ s <;> simp [hx]

end BoundedContinuousFunction

namespace LinearMap

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- The real content obtained by evaluating a linear functional on characteristic functions. -/
def toAddContent (m : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) : AddContent ℝ (univ : Set (Set X)) :=
  isSetRing_univ.addContent_of_union
    (fun s => m (BoundedContinuousFunction.indicator s (isClopen_discrete s)))
    (by simp) (by
      intro s _ _ _ hst
      rw [BoundedContinuousFunction.indicator_union _ _ hst, map_add])

@[simp 900] -- Prefer normalization at the whole space to expanding the content.
theorem toAddContent_apply (m : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (s : Set X) :
    m.toAddContent s = m (BoundedContinuousFunction.indicator s (isClopen_discrete s)) :=
  (rfl)

@[simp]
theorem toAddContent_univ (m : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) : m.toAddContent univ = m 1 := by
  simp

end LinearMap

namespace PositiveLinearMap

/-- The content of a positive functional is nonnegative. -/
theorem toAddContent_nonneg {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (s : Set X) : 0 ≤ m.toLinearMap.toAddContent s :=
  m.map_nonneg (BoundedContinuousFunction.indicator_nonneg _ _)

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- A positive functional on the bounded functions on an infinite discrete space which takes the
same value at the characteristic functions of all points vanishes on finitely supported
functions. -/
theorem map_eq_zero_of_finite_support_of_indicator_singleton_eq [Infinite X]
    (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (x₀ : X)
    (hm : ∀ x, m (.indicator {x} (isClopen_discrete _)) =
      m (.indicator {x₀} (isClopen_discrete _)))
    {f : X →ᵇ ℝ} (hf : (Function.support f).Finite) : m f = 0 := by
  set c := m (.indicator {x₀} (isClopen_discrete _))
  -- `N` distinct points have characteristic functions summing to at most `1`, so `N c ≤ m 1`.
  have hle (N : ℕ) : N * c ≤ m 1 := by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X N
    have hpt (y : X) :
        (∑ x ∈ s, BoundedContinuousFunction.indicator {x} (isClopen_discrete _)) y ≤
          (1 : X →ᵇ ℝ) y := by
      classical
      simp only [FunLike.coe_sum, Finset.sum_apply, BoundedContinuousFunction.indicator_apply,
        Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Finset.sum_ite_eq]
      split_ifs <;> simp
    -- The order on bounded functions is, by definition, the pointwise order.
    have hsum : ∑ x ∈ s, BoundedContinuousFunction.indicator {x} (isClopen_discrete _) ≤ 1 :=
      hpt
    calc (N : ℝ) * c = ∑ x ∈ s, m (.indicator {x} (isClopen_discrete _)) := by simp [hm, hs]
      _ = m (∑ x ∈ s, .indicator {x} (isClopen_discrete _)) := (map_sum m _ s).symm
      _ ≤ m 1 := OrderHomClass.mono m hsum
  have hc : c = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (m.map_nonneg (BoundedContinuousFunction.indicator_nonneg _ _))
    obtain ⟨N, hN⟩ := exists_nat_gt (m 1 / ε)
    have h₁ : m 1 < N * ε := (div_lt_iff₀ hε).1 hN
    nlinarith [hle N, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  -- A finitely supported function is a finite combination of characteristic functions of points.
  have hfsum : f = ∑ x ∈ hf.toFinset, f x • .indicator {x} (isClopen_discrete _) := by
    classical
    ext y
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      BoundedContinuousFunction.indicator_apply, Set.indicator_apply, Set.mem_singleton_iff,
      Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Set.Finite.mem_toFinset, Function.mem_support]
    grind
  rw [hfsum, map_sum]
  simp [map_smul, hm, hc]

section ofAddContent

/-! ### Integration against a nonnegative content

A nonnegative real content `ν` on all subsets of `X` is integrated first on finite-valued
functions, by `∑ c, c * ν {x | f x = c}`, and then on all bounded functions by uniform
approximation. For the finite sums we use `AddContent.integralSimple`, with every subset
measurable. -/

/-- Every subset is measurable, so every finite-valued function on `X` is a simple function. -/
private local instance : MeasurableSpace X := ⊤

variable (ν : AddContent ℝ (univ : Set (Set X)))

/-- The integral of bounded functions against `ν`, extending `AddContent.integralSimple` by
continuity. It is meaningful when `ν` is nonnegative. -/
private def integral : (X →ᵇ ℝ) →L[ℝ] ℝ :=
  (ν.integralSimple isSetRing_univ fun _ _ => mem_univ _).extendOfNorm
    (SimpleFunc.toBoundedContinuousFunctionLinearMap ℝ)

variable {ν} (hν : ∀ s, 0 ≤ ν s)
include hν

private theorem norm_integralSimple_le (g : SimpleFunc X ℝ) :
    ‖ν.integralSimple isSetRing_univ (fun _ _ => mem_univ _) g‖ ≤
      ν univ * ‖SimpleFunc.toBoundedContinuousFunctionLinearMap ℝ g‖ := by
  rw [Real.norm_eq_abs, mul_comm]
  exact AddContent.abs_integralSimple_le _ _ (fun s _ => hν s) fun x => by
    simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x

private theorem integral_toBoundedContinuousFunctionLinearMap (g : SimpleFunc X ℝ) :
    integral ν (SimpleFunc.toBoundedContinuousFunctionLinearMap ℝ g) =
      ν.integralSimple isSetRing_univ (fun _ _ => mem_univ _) g :=
  LinearMap.extendOfNorm_eq SimpleFunc.denseRange_toBoundedContinuousFunctionLinearMap
    ⟨_, norm_integralSimple_le hν⟩ g

private theorem norm_integral_apply_le (f : X →ᵇ ℝ) : ‖integral ν f‖ ≤ ν univ * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le SimpleFunc.denseRange_toBoundedContinuousFunctionLinearMap _
    (norm_integralSimple_le hν) f

private theorem integral_indicator (s : Set X) :
    integral ν (BoundedContinuousFunction.indicator s (isClopen_discrete s)) = ν s := by
  have := integral_toBoundedContinuousFunctionLinearMap hν (SimpleFunc.piecewise s
    MeasurableSpace.measurableSet_top (SimpleFunc.const X 1) (SimpleFunc.const X 0))
  rwa [SimpleFunc.toBoundedContinuousFunctionLinearMap_apply,
    SimpleFunc.toBoundedContinuousFunction_piecewise_const, AddContent.integralSimple_piecewise,
    one_smul, one_mul] at this

/-- The integral against a nonnegative content is positive. -/
private theorem integral_nonneg {f : X →ᵇ ℝ} (hf : 0 ≤ f) : 0 ≤ integral ν f := by
  have h₁ : integral ν 1 = ν univ := by
    simpa using integral_indicator hν univ
  refine LinearMapClass.apply_nonneg_of_abs_apply_le_mul_norm (integral ν) (fun g => ?_)
    (BoundedContinuousFunction.norm_norm_smul_one_sub_le_of_nonneg hf)
  rw [h₁, ← Real.norm_eq_abs]
  exact norm_integral_apply_le hν g

omit hν in
/-- A positive functional on bounded functions integrates finite-valued functions against its
content. -/
private theorem comp_toBoundedContinuousFunctionLinearMap (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    m.toLinearMap ∘ₗ SimpleFunc.toBoundedContinuousFunctionLinearMap ℝ =
      m.toLinearMap.toAddContent.integralSimple isSetRing_univ fun _ _ => mem_univ _ := by
  ext g
  induction g using SimpleFunc.induction with
  | const c hs =>
    rw [LinearMap.comp_apply, SimpleFunc.toBoundedContinuousFunctionLinearMap_apply,
      SimpleFunc.toBoundedContinuousFunction_piecewise_const, AddContent.integralSimple_piecewise]
    simp
  | add _ hf hg => simp_all

omit hν in
/-- A positive functional on bounded functions is the integral against its content. -/
private theorem integral_toAddContent (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (f : X →ᵇ ℝ) :
    integral m.toLinearMap.toAddContent f = m f := by
  let mL : (X →ᵇ ℝ) →L[ℝ] ℝ :=
    { toLinearMap := m.toLinearMap
      cont := PositiveLinearMap.continuous_of_forall_le_norm_smul m (u := 1) fun f x => by
        simpa using f.apply_le_norm x }
  have h := LinearMap.extendOfNorm_unique SimpleFunc.denseRange_toBoundedContinuousFunctionLinearMap
    _ (norm_integralSimple_le m.toAddContent_nonneg) mL
    (comp_toBoundedContinuousFunctionLinearMap m)
  exact congrArg (· f) h

end ofAddContent

variable (X) in
/-- On a discrete space, positive linear functionals on bounded real functions correspond to
nonnegative finitely additive real set functions on all subsets, by evaluating at
characteristic functions. The inverse integrates a bounded function against the content. -/
def addContentEquiv :
    ((X →ᵇ ℝ) →ₚ[ℝ] ℝ) ≃ {ν : AddContent ℝ (univ : Set (Set X)) // ∀ s, 0 ≤ ν s} where
  toFun m := ⟨m.toLinearMap.toAddContent, m.toAddContent_nonneg⟩
  invFun ν := mk₀ (integral ν.val).toLinearMap fun _ hf => integral_nonneg ν.property hf
  left_inv m := by
    ext f
    exact integral_toAddContent m f
  right_inv ν := by
    ext s
    exact integral_indicator ν.property s

@[simp]
theorem coe_addContentEquiv_apply (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    (addContentEquiv X m : AddContent ℝ (univ : Set (Set X))) = m.toLinearMap.toAddContent :=
  (rfl)

/-- The functional associated to a content takes the value `ν s` at the characteristic
function of `s`. -/
@[simp]
theorem addContentEquiv_symm_apply_indicator
    (ν : {ν : AddContent ℝ (univ : Set (Set X)) // ∀ s, 0 ≤ ν s}) (s : Set X) :
    (addContentEquiv X).symm ν (BoundedContinuousFunction.indicator s (isClopen_discrete s)) =
      ν.val s :=
  integral_indicator ν.property s

/-- The functional associated to a content takes its total mass at the constant one. -/
@[simp]
theorem addContentEquiv_symm_apply_one
    (ν : {ν : AddContent ℝ (univ : Set (Set X)) // ∀ s, 0 ≤ ν s}) :
    (addContentEquiv X).symm ν 1 = ν.val univ := by
  simpa using addContentEquiv_symm_apply_indicator ν univ

end PositiveLinearMap

/-! ### Naturality and equivariance

Precomposition with a map `r : X → Y` of discrete spaces corresponds to pushing contents forward
along `r`. In particular, for an action of a group `Γ` on `X`, a positive functional is invariant
under `f ↦ f (γ⁻¹ • ·)` exactly when its content is invariant under translation of sets. -/

section Naturality

open scoped Pointwise

variable {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y]
  [DiscreteTopology Y]

/-- Precomposing a functional with a map `r` of discrete spaces pushes its content forward
along `r`. -/
@[simp]
theorem LinearMap.toAddContent_comp_compContinuousₗ (m : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (r : X → Y) :
    (m ∘ₗ BoundedContinuousFunction.compContinuousₗ ℝ ℝ
        ⟨r, continuous_of_discreteTopology⟩).toAddContent =
      m.toAddContent.map r fun _ _ => mem_univ _ := by
  ext s
  simp

namespace PositiveLinearMap

/-- **Naturality of the correspondence between functionals and contents.** The functional
associated to the pushforward of a content `ν` along a map `r` of discrete spaces is the
functional associated to `ν` composed with precomposition by `r`. -/
theorem addContentEquiv_symm_mapNonneg
    (ν : {ν : AddContent ℝ (univ : Set (Set X)) // ∀ s, 0 ≤ ν s}) (r : X → Y) :
    (addContentEquiv Y).symm (AddContent.mapNonneg r ν) =
      ((addContentEquiv X).symm ν).comp (BoundedContinuousFunction.compContinuousPositiveLinearMap
        ℝ ℝ ⟨r, continuous_of_discreteTopology⟩) := by
  refine (addContentEquiv Y).symm_apply_eq.2 (Subtype.ext ?_)
  -- The content of `(addContentEquiv X).symm ν` is `ν`; the remaining steps are `simp` lemmas.
  have hν := congrArg Subtype.val ((addContentEquiv X).apply_symm_apply ν)
  rw [coe_addContentEquiv_apply] at hν
  simp [hν]

/-- The functional associated to the pushforward of a content `ν` along a map `r` of discrete
spaces integrates `f` as the functional associated to `ν` integrates `f ∘ r`. -/
@[simp]
theorem addContentEquiv_symm_mapNonneg_apply
    (ν : {ν : AddContent ℝ (univ : Set (Set X)) // ∀ s, 0 ≤ ν s}) (r : X → Y) (f : Y →ᵇ ℝ) :
    (addContentEquiv Y).symm (AddContent.mapNonneg r ν) f =
      (addContentEquiv X).symm ν (f.compContinuous ⟨r, continuous_of_discreteTopology⟩) := by
  simp [addContentEquiv_symm_mapNonneg]

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- **Equivariance of the correspondence between functionals and contents.** For an action of a
group `Γ` on a discrete space `X`, a positive functional on `X →ᵇ ℝ` is invariant under
`f ↦ f (γ⁻¹ • ·)` for every `γ` exactly when its content is invariant under translation of sets
by every `γ`. -/
theorem forall_apply_compContinuous_smul_iff_toAddContent_smul
    (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) :
    (∀ (γ : Γ) (f : X →ᵇ ℝ),
        m (f.compContinuous ⟨(γ⁻¹ • ·), continuous_of_discreteTopology⟩) = m f) ↔
      ∀ (γ : Γ) (s : Set X),
        m.toLinearMap.toAddContent (γ • s) = m.toLinearMap.toAddContent s := by
  rw [← AddContent.forall_map_smul_eq_iff]
  refine ⟨fun h γ => ?_, fun h γ f => ?_⟩
  · -- The content of `f ↦ m (f (γ • ·))` is the pushforward along `γ • ·`.
    rw [← LinearMap.toAddContent_comp_compContinuousₗ]
    congr 1
    ext f
    simpa using h γ⁻¹ f
  · -- `m` is the functional of its content, which is fixed by pushforward along `γ⁻¹ • ·`.
    have hm := (addContentEquiv X).symm_apply_apply m
    rw [← hm, ← addContentEquiv_symm_mapNonneg_apply]
    congr 2
    refine Subtype.ext ?_
    rw [AddContent.coe_mapNonneg, coe_addContentEquiv_apply]
    exact h γ⁻¹

end PositiveLinearMap

end Naturality
