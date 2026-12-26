/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Single
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.WellFounded
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Summing over predecessors of multi-indices

Grouping pairs `(i, μ)` by `ν = μ + single i 1` turns a product sum into the sum of the
contributions from the immediate predecessors of each multi-index. In particular, a nonnegative
recurrence bounded by such a weighted sum is summable when the weights have total mass below one.
This applies to majorants for Taylor coefficients in countably many variables.

An unconditionally convergent series `∑ i, T i (x i)` of values of linear maps `T i` lies in the
closure of the range of the finite synthesis map `Finsupp.lsum ℕ T`, over any semiring `R`
(`Finsupp.mem_closure_range_lsum_of_hasSum`).
-/

public section

open Finset
open Finsupp (single sigmaSupportEquiv sigmaSupportEquiv_apply)

variable {ι : Type*}

/-- Regroup an unconditionally convergent series by the multi-index obtained by increasing
the indicated coordinate by one. -/
theorem HasSum.sum_support_sub_single {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ι × (ι →₀ ℕ) → E} {a : E} (h : HasSum f a) :
    HasSum (fun ν : ι →₀ ℕ ↦ ∑ i ∈ ν.support, f (i, ν - single i 1)) a := by
  refine ((sigmaSupportEquiv ι).hasSum_iff.mpr h).sigma_of_finite.congr_fun fun ν ↦ ?_
  simp only [Function.comp_apply, sigmaSupportEquiv_apply]
  exact (sum_attach ν.support fun i ↦ f (i, ν - single i 1)).symm

/-- A nonnegative family on multi-indices is summable if away from zero it is bounded by a
weighted sum over predecessors with nonnegative weights of total mass less than one. -/
theorem Finsupp.summable_of_le_sum_sub_single {b : (ι →₀ ℕ) → ℝ} {w : ι → ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hs : Summable w) (hlt : ∑' i, w i < 1)
    (h : ∀ ν ≠ 0, b ν ≤ ∑ i ∈ ν.support, w i * b (ν - single i 1)) :
    Summable b := by
  classical
  refine summable_of_sum_le (c := b 0 / (1 - ∑' i, w i)) hb fun u ↦ ?_
  -- Enlarge to a finite box closed under taking predecessors.
  let s := Iic (u.sup id)
  have hu : u ⊆ s := fun ν hν ↦ mem_Iic.mpr (le_sup (f := id) hν)
  let g := (s : Set (ι →₀ ℕ)).indicator b
  have heq (ν) (hν : ν ∈ s) : g ν = b ν := Set.indicator_of_mem hν b
  have hg : 0 ≤ g := Set.indicator_nonneg fun i _ ↦ hb i
  have hsum : HasSum g (∑ ν ∈ s, b ν) := hasSum_subtype_iff_indicator.mp (s.hasSum b)
  let a (ν : ι →₀ ℕ) := ∑ i ∈ ν.support, w i * g (ν - single i 1)
  have hp : HasSum a ((∑' i, w i) * ∑ ν ∈ s, b ν) :=
    (hs.hasSum.mul hsum (hs.mul_of_nonneg hsum.summable hw hg)).sum_support_sub_single
  have ha (ν) : 0 ≤ a ν := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hg _)
  have hle : ∑ ν ∈ s.erase 0, b ν ≤ (∑' i, w i) * ∑ ν ∈ s, b ν := by
    apply le_trans _ ((hp.summable.sum_le_tsum (s.erase 0) fun i _ ↦ ha i).trans_eq hp.tsum_eq)
    apply Finset.sum_le_sum
    intro ν hν
    obtain ⟨hne, hm⟩ := mem_erase.mp hν
    refine (h ν hne).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : ν - single i 1 ∈ s := mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hm))
    rw [heq _ hi]
  refine (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ ↦ hb i)).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  have hz : (0 : ι →₀ ℕ) ∈ s := mem_Iic.mpr zero_le
  linarith [sum_erase_add s b hz]

/-- The recurrence with a prescribed nonnegative initial value and predecessor weights
of mass less than one has a nonnegative summable solution. -/
theorem Finsupp.exists_summable_eq_sum_sub_single {w : ι → ℝ}
    (hw : 0 ≤ w) (hs : Summable w) (hlt : ∑' i, w i < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ b : (ι →₀ ℕ) → ℝ, 0 ≤ b ∧ Summable b ∧ b 0 = C ∧
      ∀ ν ≠ 0, b ν = ∑ i ∈ ν.support, w i * b (ν - single i 1) := by
  classical
  let step (ν : ι →₀ ℕ) (prev : ∀ μ, μ < ν → ℝ) :=
    if ν = 0 then C else
      ∑ i ∈ ν.support.attach, w i.val * prev (ν - single i.val 1) (sub_single_one_lt i.property)
  let b := wellFounded_lt.fix (C := fun _ : ι →₀ ℕ ↦ ℝ) step
  have hzero : b 0 = C := by
    unfold b
    rw [WellFounded.fix_eq]
    simp [step]
  have he (ν) (hne : ν ≠ 0) : b ν = ∑ i ∈ ν.support, w i * b (ν - single i 1) := by
    conv_lhs => unfold b; rw [WellFounded.fix_eq]
    simp only [step, ite_eq_right hne]
    exact sum_attach ν.support fun i ↦ w i * b (ν - single i 1)
  have hb : 0 ≤ b := by
    intro ν
    induction ν using WellFoundedLT.induction with
    | ind ν ih =>
      rcases eq_or_ne ν 0 with rfl | hν
      · exact hC.trans_eq hzero.symm
      · rw [he ν hν]
        exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i) (ih _ (sub_single_one_lt hi))
  exact ⟨b, hb, summable_of_le_sum_sub_single hb hw hs hlt (fun ν hν ↦ (he ν hν).le), hzero, he⟩

/-- A vector with an unconditional expansion `∑ i, T i (x i)` lies in the closure of the finite
syntheses, for an arbitrary family of linear maps `T`. -/
theorem Finsupp.mem_closure_range_lsum_of_hasSum {R E F : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (T : ι → E →ₗ[R] F) {x : ι → E} {y : F}
    (h : HasSum (fun i ↦ T i (x i)) y) : y ∈ closure (Set.range (Finsupp.lsum ℕ T)) := by
  classical
  refine mem_closure_of_tendsto h (.of_forall fun s ↦ ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩)
  simp only [map_sum, Finsupp.lsum_single]
