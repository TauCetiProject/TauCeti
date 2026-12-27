/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

/-!
# Countable norm-controlled approximation of bounded continuous functions on compact sets

On a Tychonoff (`T35Space`) space `E`, any countable family of second-countable compact sets
`K i ⊆ E` admits a single countable family `ℱ ⊆ E →ᵇ ℝ` that approximates every `f : E →ᵇ ℝ`
uniformly on each `K i` within `ε` by some `g ∈ ℱ` satisfying `‖g‖ ≤ ‖f‖ + ε`
(`BoundedContinuousFunction.exists_countable_approx_on_compacts`).

## Main results

* `BoundedContinuousFunction.exists_countable_approx_on_compacts`: existence of a countable family
  in `E →ᵇ ℝ` uniformly approximating every bounded continuous function on countably many
  second-countable compact sets with sup-norm control.
-/

public section

open Set Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- Given a countable family of second-countable compact sets `K i` in a Tychonoff space `E`,
there exists a countable family `ℱ ⊆ E →ᵇ ℝ` that approximates every `f : E →ᵇ ℝ` uniformly on
each `K i` within `ε` by some `g ∈ ℱ` with `‖g‖ ≤ ‖f‖ + ε`. -/
theorem exists_countable_approx_on_compacts {E ι : Type*} [TopologicalSpace E] [T35Space E]
    [Countable ι] (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    (hK_sc : ∀ i, SecondCountableTopology (K i)) :
    ∃ ℱ : Set (E →ᵇ ℝ), ℱ.Countable ∧
      ∀ (i : ι) (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ ℱ, (∀ x ∈ K i, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
  have hex (i : ι) : ∃ D : Set (E →ᵇ ℝ), D.Countable ∧
      ∀ (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ D, (∀ x ∈ K i, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
    have : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hK i)
    have : SecondCountableTopology (K i) := hK_sc i
    obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense C(K i, ℝ)
    have he : IsClosedEmbedding (stoneCechUnit ∘ (Subtype.val : K i → E)) :=
      (continuous_stoneCechUnit.comp continuous_subtypeVal).isClosedEmbedding
        (injective_stoneCechUnit_of_t35Space.comp Subtype.val_injective)
    have hext (h : C(K i, ℝ)) :
        ∃ g : E →ᵇ ℝ, ‖g‖ ≤ ‖h‖ ∧ ∀ x : K i, g x = h x := by
      obtain ⟨ext', hext'_mem, hext'_eq⟩ :=
        (mkOfCompact h).exists_extension_forall_mem_Icc_of_isClosedEmbedding
          (a := -‖h‖) (b := ‖h‖) (fun x ↦ abs_le.1 (by
            simpa only [mkOfCompact_apply, Real.norm_eq_abs] using h.norm_coe_le_norm x))
          (by linarith [norm_nonneg h]) he
      refine ⟨ext'.compContinuous ⟨stoneCechUnit, continuous_stoneCechUnit⟩,
        (norm_le (norm_nonneg h)).2 fun x ↦ by
          simpa only [compContinuous_apply, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_le] using
            mem_Icc.1 (hext'_mem (stoneCechUnit x)),
        fun x ↦ by
          simpa only [compContinuous_apply, ContinuousMap.coe_mk, Function.comp_apply,
            mkOfCompact_apply] using congrFun hext'_eq x⟩
    choose ext h_norm h_res using hext
    refine ⟨ext '' S, hS_count.image ext, fun f ε hε ↦ ?_⟩
    let fK : C(K i, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
    obtain ⟨h, hhS, hdist⟩ := Metric.mem_closure_iff.1 (hS_dense fK) ε hε
    refine ⟨ext h, mem_image_of_mem ext hhS, fun x hx ↦ ?_, ?_⟩
    · rw [h_res h ⟨x, hx⟩, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt hdist
    · have hfK_le : ‖fK‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le fK (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm x.val
      have hh_le : ‖h‖ ≤ ‖fK‖ + ε := by
        have := norm_sub_norm_le h fK
        rw [← dist_eq_norm, dist_comm] at this
        linarith
      linarith [h_norm h]
  choose D hD_count hD_approx using hex
  exact ⟨⋃ i, D i, Set.countable_iUnion hD_count, fun i f ε hε ↦
    let ⟨g, hgD, hfg, hgn⟩ := hD_approx i f hε
    ⟨g, mem_iUnion.2 ⟨i, hgD⟩, hfg, hgn⟩⟩

end BoundedContinuousFunction
