/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
public import TauCeti.Topology.Instances.CantorSpace
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The coding map of an iterated function system

Let `F : TauCeti.IFS ι X` be an iterated function system with a finite index type `ι`, carrying the
discrete topology, so that the space `ℕ → ι` of sequences of indices, with the product topology, is
compact. A *coding map* of `F` (`TauCeti.IFS.IsCodingMap`) is a continuous map
`π : (ℕ → ι) → X` with `π ω = F (ω 0) (π (σ ω))` for every sequence `ω`, where
`σ ω = fun n ↦ ω (n + 1)` is the shifted sequence; equivalently, `π ∘ Stream'.cons i = F i ∘ π`
for every index `i` (`TauCeti.IFS.IsCodingMap.apply_cons`, `TauCeti.IFS.IsCodingMap.comp_cons`).
Iterating the equation, `π ω = f_(ω|n) (π (σⁿ ω))`, where `ω|n` is the word
`[ω 0, …, ω (n - 1)]` and `f_w` is `F.wordMap w` (`TauCeti.IFS.IsCodingMap.apply_eq_wordMap`).
Conversely `π` sends a word `w` followed by `ω` to `f_w (π ω)`
(`TauCeti.IFS.IsCodingMap.apply_prependWord`).

The main results are these.

* A system has at most one coding map, in every metric space
  (`TauCeti.IFS.IsCodingMap.unique`): the supremum distance between two coding maps is at most the
  largest ratio times itself.
* On a nonempty complete metric space there is exactly one coding map
  (`TauCeti.IFS.existsUnique_isCodingMap`), the map `F.codingMap`: it is the fixed point of the
  operator `g ↦ (ω ↦ F (ω 0) (g (σ ω)))` on the complete metric space `C(ℕ → ι, X)`, a contraction
  with constant the largest ratio.
* A system with an attractor has a coding map, with no completeness assumption
  (`TauCeti.IFS.IsAttractor.exists_isCodingMap`): the attractor is compact, hence complete, and
  invariant, and the coding map of the restricted system on it is a coding map of `F`.
* The range of a coding map is the attractor (`TauCeti.IFS.IsCodingMap.range_eq`): it is a
  nonempty compact invariant set. More precisely, a coding map sends the cylinder of sequences
  beginning with `ω|n` onto `f_(ω|n)(K)` (`TauCeti.IFS.IsCodingMap.image_cylinder`), and
  `{π ω} = ⋂ n, f_(ω|n)(K)` (`TauCeti.IFS.IsCodingMap.iInter_wordMap_image`).
* `π ω` is the limit of `f_(ω|n)(x)` for every point `x`
  (`TauCeti.IFS.IsCodingMap.tendsto_wordMap`), and two sequences agreeing in their first `n` terms
  have images at distance at most `diam K · (max rᵢ)ⁿ`
  (`TauCeti.IFS.IsCodingMap.dist_le_of_mem_cylinder`).
* A coding map is injective exactly when the images `F i '' K` of the attractor are pairwise
  disjoint and every map is injective on `K` (`TauCeti.IFS.IsCodingMap.injective_iff`).

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 3.1(3), items (iii) to (vii).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, proof of Theorem 2.1.1.
-/

public section

open Filter Function Metric Set PiNat Topology
open scoped NNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X]

section Ratio

variable (F : IFS ι X)

/-- The ratio of the word of the first `n` terms of a sequence is at most `(max rᵢ)ⁿ`. -/
private theorem coe_wordRatio_ofFn_le (ω : ℕ → ι) (n : ℕ) :
    (F.wordRatio (List.ofFn fun k : Fin n ↦ ω k) : ℝ) ≤ F.maxRatio ^ n := by
  simpa using NNReal.coe_le_coe.2 (F.wordRatio_le_maxRatio_pow (List.ofFn fun k : Fin n ↦ ω k))

end Ratio

variable [TopologicalSpace ι] (F : IFS ι X)

/-- A coding map of an iterated function system `F`: a continuous map `π : (ℕ → ι) → X` with
`π ω = F (ω 0) (π (fun n ↦ ω (n + 1)))` for every sequence `ω` of indices. -/
structure IsCodingMap (π : (ℕ → ι) → X) : Prop where
  /-- A coding map is continuous. -/
  continuous : Continuous π
  /-- A coding map satisfies the coding equation. -/
  apply_eq : ∀ ω, π ω = F (ω 0) (π fun n ↦ ω (n + 1))

variable {F}

theorem isCodingMap_iff {π : (ℕ → ι) → X} :
    F.IsCodingMap π ↔ Continuous π ∧ ∀ ω, π ω = F (ω 0) (π fun n ↦ ω (n + 1)) :=
  ⟨fun h ↦ ⟨h.continuous, h.apply_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsCodingMap

variable {π : (ℕ → ι) → X}

/-- Iterating the coding equation: `π ω = f_(ω|n) (π (σⁿ ω))`, where `ω|n` is the word of the first
`n` terms of `ω`. -/
theorem apply_eq_wordMap (hπ : F.IsCodingMap π) (ω : ℕ → ι) (n : ℕ) :
    π ω = F.wordMap (List.ofFn fun k : Fin n ↦ ω k) (π fun m ↦ ω (m + n)) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [hπ.apply_eq ω, ih, List.ofFn_succ, wordMap_cons]
    simp [add_assoc]

/-- A coding map sends the sequence `i` followed by `η` to `F i (π η)`. -/
theorem apply_cons (hπ : F.IsCodingMap π) (i : ι) (η : ℕ → ι) :
    π (Stream'.cons i η) = F i (π η) :=
  -- `Stream'.cons i η` has first term `i` and shift `η` by definition
  hπ.apply_eq _

/-- The coding equation in composition form: `π ∘ Stream'.cons i = F i ∘ π`. -/
theorem comp_cons (hπ : F.IsCodingMap π) (i : ι) : π ∘ Stream'.cons i = F i ∘ π :=
  funext (hπ.apply_cons i)

/-- A coding map sends the sequence `w` followed by `ω` to `f_w (π ω)`. -/
theorem apply_prependWord (hπ : F.IsCodingMap π) (w : List ι) (ω : ℕ → ι) :
    π (prependWord w ω) = F.wordMap w (π ω) := by
  induction w with
  | nil => simp
  | cons i w ih => simp [hπ.apply_eq (prependWord (i :: w) ω), ih]

/-- A coding map sends the constant sequence `i` to a fixed point of `F i`. -/
theorem isFixedPt_apply_const (hπ : F.IsCodingMap π) (i : ι) :
    IsFixedPt (F i) (π fun _ ↦ i) :=
  (hπ.apply_eq fun _ ↦ i).symm

/-- Every map of the system sends the range of a coding map into itself. -/
theorem mapsTo_range (hπ : F.IsCodingMap π) (i : ι) : MapsTo (F i) (range π) (range π) := by
  rintro _ ⟨η, rfl⟩
  exact ⟨_, hπ.apply_cons i η⟩

/-- The range of a coding map is invariant under the system. -/
theorem iUnion_image_range (hπ : F.IsCodingMap π) : ⋃ i, F i '' range π = range π := by
  refine Subset.antisymm (iUnion_subset fun i ↦ (hπ.mapsTo_range i).image_subset)
    fun x ⟨ω, hω⟩ ↦ ?_
  exact mem_iUnion.2 ⟨ω 0, _, mem_range_self _, (hπ.apply_eq ω).symm.trans hω⟩

/-- A coding map is bounded, its domain being compact. -/
theorem isBounded_range [Finite ι] (hπ : F.IsCodingMap π) :
    Bornology.IsBounded (range π) :=
  (isCompact_range hπ.continuous).isBounded

end IsCodingMap

/-! ### Uniqueness and existence -/

section Operator

variable (F) [DiscreteTopology ι]

/-- The operator `g ↦ (ω ↦ F (ω 0) (g (σ ω)))` on continuous maps `(ℕ → ι) → X`, whose fixed points
are the coding maps. -/
private def codingStep (g : C(ℕ → ι, X)) : C(ℕ → ι, X) where
  toFun ω := F (ω 0) (g fun n ↦ ω (n + 1))
  continuous_toFun :=
    Continuous.comp (g := fun p : ι × X ↦ F p.1 p.2)
      (continuous_prod_of_discrete_left.2 F.continuous)
      (f := fun ω : ℕ → ι ↦ (ω 0, g fun n ↦ ω (n + 1))) (by fun_prop)

private theorem codingStep_apply (g : C(ℕ → ι, X)) (ω : ℕ → ι) :
    F.codingStep g ω = F (ω 0) (g fun n ↦ ω (n + 1)) :=
  (rfl)

variable [Finite ι]

/-- The operator `g ↦ (ω ↦ F (ω 0) (g (σ ω)))` contracts the supremum distance by the largest
ratio. -/
private theorem contractingWith_codingStep : ContractingWith F.maxRatio F.codingStep := by
  refine ⟨F.maxRatio_lt_one, LipschitzWith.of_dist_le_mul fun g h ↦ ?_⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun ω ↦ ?_
  rw [codingStep_apply, codingStep_apply]
  exact ((F.lipschitz _).dist_le_mul _ _).trans (mul_le_mul (F.ratio_le_maxRatio _)
    (ContinuousMap.dist_apply_le_dist _) dist_nonneg F.maxRatio.coe_nonneg)

omit [Finite ι] in
variable {F} in
private theorem isCodingMap_iff_isFixedPt_codingStep {g : C(ℕ → ι, X)} :
    F.IsCodingMap g ↔ IsFixedPt F.codingStep g := by
  rw [isCodingMap_iff, IsFixedPt, ContinuousMap.ext_iff]
  simp only [codingStep_apply, g.continuous, true_and]
  exact forall_congr' fun _ ↦ eq_comm

end Operator

variable [Finite ι]

section Discrete

variable [DiscreteTopology ι]

/-- An iterated function system with a finite index type has at most one coding map. No
completeness is needed: the coding maps are the fixed points of a contraction. -/
theorem IsCodingMap.unique {π π' : (ℕ → ι) → X} (hπ : F.IsCodingMap π)
    (hπ' : F.IsCodingMap π') : π = π' := by
  have := (F.contractingWith_codingStep.fixedPoint_unique'
    ((isCodingMap_iff_isFixedPt_codingStep (g := ⟨π, hπ.continuous⟩)).1 hπ)
    ((isCodingMap_iff_isFixedPt_codingStep (g := ⟨π', hπ'.continuous⟩)).1 hπ'))
  exact congrArg (⇑) this

section Complete

variable (F) [CompleteSpace X] [Nonempty X]

/-- The coding map of an iterated function system with a finite index type on a nonempty complete
metric space: the unique continuous map `π : (ℕ → ι) → X` with `π ω = F (ω 0) (π (σ ω))`. -/
noncomputable def codingMap : (ℕ → ι) → X :=
  -- a point of `X` makes `C(ℕ → ι, X)` nonempty, as the contraction mapping theorem requires
  have : Inhabited X := Classical.inhabited_of_nonempty ‹_›
  ⇑(ContractingWith.fixedPoint F.codingStep F.contractingWith_codingStep)

theorem isCodingMap_codingMap : F.IsCodingMap F.codingMap :=
  have : Inhabited X := Classical.inhabited_of_nonempty ‹_›
  isCodingMap_iff_isFixedPt_codingStep.2 (ContractingWith.fixedPoint_isFixedPt _)

theorem continuous_codingMap : Continuous F.codingMap :=
  F.isCodingMap_codingMap.continuous

theorem codingMap_apply (ω : ℕ → ι) :
    F.codingMap ω = F (ω 0) (F.codingMap fun n ↦ ω (n + 1)) :=
  F.isCodingMap_codingMap.apply_eq ω

/-- The coding map sends the sequence `i` followed by `η` to `F i (F.codingMap η)`. -/
@[simp]
theorem codingMap_cons (i : ι) (η : ℕ → ι) :
    F.codingMap (Stream'.cons i η) = F i (F.codingMap η) :=
  F.isCodingMap_codingMap.apply_cons i η

/-- The coding equation of `F.codingMap` in composition form. -/
theorem codingMap_comp_cons (i : ι) : F.codingMap ∘ Stream'.cons i = F i ∘ F.codingMap :=
  F.isCodingMap_codingMap.comp_cons i

variable {F} in
theorem IsCodingMap.eq_codingMap {π : (ℕ → ι) → X} (hπ : F.IsCodingMap π) : π = F.codingMap :=
  hπ.unique F.isCodingMap_codingMap

theorem isCodingMap_iff_eq_codingMap {π : (ℕ → ι) → X} : F.IsCodingMap π ↔ π = F.codingMap :=
  ⟨IsCodingMap.eq_codingMap, fun h ↦ h ▸ F.isCodingMap_codingMap⟩

/-- **The coding map.** An iterated function system with a finite index type on a nonempty complete
metric space has exactly one continuous map `π : (ℕ → ι) → X` with `π ω = F (ω 0) (π (σ ω))` for
every `ω` (Hutchinson 1981, 3.1(3)(iii); Bishop and Peres, proof of Theorem 2.1.1). -/
theorem existsUnique_isCodingMap : ∃! π : (ℕ → ι) → X, F.IsCodingMap π :=
  ⟨F.codingMap, F.isCodingMap_codingMap, fun _ hπ ↦ hπ.eq_codingMap⟩

end Complete

/-- A system with an attractor has a coding map, with no completeness assumption: the attractor is
compact, hence complete, and the coding map of the system restricted to it is a coding map of the
system. -/
theorem IsAttractor.exists_isCodingMap {K : Set X} (hK : F.IsAttractor K) :
    ∃ π : (ℕ → ι) → X, F.IsCodingMap π := by
  have : CompleteSpace K := hK.isCompact.isComplete.completeSpace_coe
  have : Nonempty K := hK.nonempty.to_subtype
  have h := (F.restrict K hK.mapsTo).isCodingMap_codingMap
  exact ⟨fun ω ↦ (F.restrict K hK.mapsTo).codingMap ω,
    continuous_subtypeVal.comp h.continuous, fun ω ↦ by rw [h.apply_eq ω, coe_restrict_apply]⟩

end Discrete

/-! ### The range of a coding map -/

namespace IsCodingMap

variable {π : (ℕ → ι) → X} {K : Set X}

/-- **The range of a coding map is the attractor** (Hutchinson 1981, 3.1(3)(vii)): it is compact,
nonempty and invariant, and an attractor is unique. -/
theorem range_eq (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) : range π = K := by
  have := hK.nonempty_index
  exact IsAttractor.unique ⟨isCompact_range hπ.continuous, range_nonempty π,
    hπ.iUnion_image_range⟩ hK

theorem apply_mem (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) (ω : ℕ → ι) : π ω ∈ K :=
  hπ.range_eq hK ▸ mem_range_self ω

/-- A coding map sends the cylinder of sequences beginning with the word `ω|n` onto the image of the
attractor under that word (Hutchinson 1981, 3.1(3)(vi)). -/
theorem image_cylinder (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) (ω : ℕ → ι) (n : ℕ) :
    π '' cylinder ω n = F.wordMap (List.ofFn fun k : Fin n ↦ ω k) '' K := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ω', hω', rfl⟩
    rw [hπ.apply_eq_wordMap ω' n, ofFn_eq_of_mem_cylinder hω']
    exact mem_image_of_mem _ (hπ.apply_mem hK _)
  · rintro _ ⟨_, hy, rfl⟩
    rw [← hπ.range_eq hK] at hy
    obtain ⟨η, rfl⟩ := hy
    have hmem := prependWord_ofFn_mem_cylinder ω η n
    refine ⟨_, hmem, ?_⟩
    rw [hπ.apply_eq_wordMap (prependWord _ η) n, ofFn_eq_of_mem_cylinder hmem]
    congr
    ext m
    simpa [add_comm] using prependWord_apply_length_add (List.ofFn fun k : Fin n ↦ ω k) η m

/-- Two sequences agreeing in their first `n` terms have images at distance at most
`(max rᵢ)ⁿ · diam K` under a coding map. -/
theorem dist_le_of_mem_cylinder (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) {ω ω' : ℕ → ι}
    {n : ℕ} (h : ω' ∈ cylinder ω n) :
    dist (π ω) (π ω') ≤ F.maxRatio ^ n * diam K := by
  set w := List.ofFn fun k : Fin n ↦ ω k
  have hmem : ∀ ω'' ∈ cylinder ω n, π ω'' ∈ F.wordMap w '' K := fun ω'' h'' ↦
    hπ.image_cylinder hK ω n ▸ mem_image_of_mem π h''
  have hb := (hK.isCompact.image (F.lipschitzWith_wordMap w).continuous).isBounded
  refine (dist_le_diam_of_mem hb (hmem ω (self_mem_cylinder ω n)) (hmem ω' h)).trans ?_
  exact (hK.diam_wordMap_image_le w).trans
    (mul_le_mul_of_nonneg_right (F.coe_wordRatio_ofFn_le ω n) diam_nonneg)

/-- `π ω` is the limit of the points `f_(ω|n)(x)`, for every starting point `x`
(Hutchinson 1981, 3.1(3)(iii)). -/
theorem tendsto_wordMap (hπ : F.IsCodingMap π) (ω : ℕ → ι) (x : X) :
    Tendsto (fun n ↦ F.wordMap (List.ofFn fun k : Fin n ↦ ω k) x) atTop (𝓝 (π ω)) := by
  obtain ⟨r, hr⟩ := hπ.isBounded_range.subset_closedBall x
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (F.tendsto_maxRatio_pow_mul r))
  set w := List.ofFn fun k : Fin n ↦ ω k
  calc dist (F.wordMap w x) (π ω)
      = dist (F.wordMap w x) (F.wordMap w (π fun m ↦ ω (m + n))) := by
        rw [← hπ.apply_eq_wordMap]
    _ ≤ F.wordRatio w * dist x (π fun m ↦ ω (m + n)) := (F.lipschitzWith_wordMap w).dist_le_mul _ _
    _ ≤ F.maxRatio ^ n * r := mul_le_mul (F.coe_wordRatio_ofFn_le ω n)
        (mem_closedBall'.1 (hr (mem_range_self _))) dist_nonneg (by positivity)

/-- The point `π ω` is the intersection of the images of the attractor under the words `ω|n`
(Hutchinson 1981, 3.1(3)(iii)). -/
theorem iInter_wordMap_image (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) (ω : ℕ → ι) :
    ⋂ n, F.wordMap (List.ofFn fun k : Fin n ↦ ω k) '' K = {π ω} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 (mem_iInter.2 fun n ↦
    hπ.image_cylinder hK ω n ▸ mem_image_of_mem π (self_mem_cylinder ω n)))
  have hle : ∀ n, dist (π ω) y ≤ F.maxRatio ^ n * diam K := fun n ↦ by
    obtain ⟨ω', hω', rfl⟩ := (hπ.image_cylinder hK ω n).symm ▸ mem_iInter.1 hy n
    exact hπ.dist_le_of_mem_cylinder hK hω'
  exact (dist_le_zero.1 (ge_of_tendsto' (F.tendsto_maxRatio_pow_mul _) hle)).symm

/-- A coding map is injective exactly when the images of the attractor under the maps of the system
are pairwise disjoint and every map is injective on the attractor. -/
theorem injective_iff (hπ : F.IsCodingMap π) (hK : F.IsAttractor K) :
    Injective π ↔ Pairwise (Disjoint on fun i ↦ F i '' K) ∧ ∀ i, InjOn (F i) K := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ disjoint_left.2 ?_, fun i a ha b hb hab ↦ ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hb'⟩
    rw [← hπ.range_eq hK] at ha hb
    obtain ⟨α, rfl⟩ := ha
    obtain ⟨β, rfl⟩ := hb
    -- the term `0` of `Stream'.cons k η` is `k` by definition; `Stream'.get_zero_cons` cannot
    -- rewrite here, as `η : ℕ → ι` is a `Stream' ι` only after unfolding `Stream'`
    have := congrFun (h ((hπ.apply_cons j β).trans
      (hb'.trans (hπ.apply_cons i α).symm))) 0
    exact hij this.symm
  · rw [← hπ.range_eq hK] at ha hb
    obtain ⟨α, rfl⟩ := ha
    obtain ⟨β, rfl⟩ := hb
    have := h ((hπ.apply_cons i α).trans (hab.trans (hπ.apply_cons i β).symm))
    -- `Stream'.tail (Stream'.cons i η)` is `η` by definition (`Stream'.tail_cons` cannot rewrite
    -- here, for the same reason as above)
    exact congrArg (π ∘ Stream'.tail) this
  · rintro ⟨hd, hinj⟩
    -- Equal images force equal first terms, by disjointness, and then equal images of the shifts,
    -- by injectivity; induction on the position gives equality of all terms.
    have step : ∀ ω ω' : ℕ → ι, π ω = π ω' →
        ω 0 = ω' 0 ∧ (π fun n ↦ ω (n + 1)) = π fun n ↦ ω' (n + 1) := by
      intro ω ω' h
      rw [hπ.apply_eq ω, hπ.apply_eq ω'] at h
      have h0 : ω 0 = ω' 0 := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hπ.apply_mem hK _, h⟩
          (mem_image_of_mem _ (hπ.apply_mem hK _))
      rw [h0] at h
      exact ⟨h0, hinj _ (hπ.apply_mem hK _) (hπ.apply_mem hK _) h⟩
    have hall : ∀ n (ω ω' : ℕ → ι), π ω = π ω' → ω n = ω' n := by
      intro n
      induction n with
      | zero => exact fun ω ω' h ↦ (step ω ω' h).1
      | succ _ ih => exact fun ω ω' h ↦ ih _ _ (step ω ω' h).2
    exact fun ω ω' h ↦ funext fun n ↦ hall n ω ω' h

end IsCodingMap

section Complete

variable (F) [DiscreteTopology ι] [CompleteSpace X] [Nonempty X] [Nonempty ι]

/-- The range of the coding map is the attractor. -/
theorem range_codingMap : range F.codingMap = F.attractor :=
  F.isCodingMap_codingMap.range_eq F.isAttractor_attractor

end Complete

end TauCeti.IFS
