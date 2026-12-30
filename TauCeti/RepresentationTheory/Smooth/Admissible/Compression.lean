/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Averaging
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.MulAction

/-!
# Compressions of admissible representations to the invariants

Let `ρ` be an admissible representation of a topological group `G` over a normed field, `C` a
compact open subgroup of invertible pro-order, and `e_C` the averaging projector onto the
finite-dimensional space `V^C`. The compression of `ρ(g)` to `V^C` is the operator `w ↦ e_C ρ(g) w`.
Since `ρ` is smooth and `V^C` is finite-dimensional, it depends locally constantly on `g`, so these
operators are bounded for `g` in a compact set.

## Main results

* `Representation.exists_forall_sum_norm_smoothAverage_le`: the compressions are bounded on compact
  sets, in terms of the values of a linear form at vectors spanning `V^C`.
-/

public section

open Module TauCeti

namespace Representation

variable {k G V : Type*} [NormedField k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **Compressions to the invariants are bounded on compact sets.** Let `ρ` be admissible, `C` a
compact open subgroup with averaging projector `e_C`, and `K` a compact subset of the group. There
are vectors `x i` spanning `V^C` and a constant `B` such that, for every linear form `φ` and every
`g ∈ K`, the sum of the `‖φ (e_C ρ(g) (x i))‖` is at most `B` times the sum of the `‖φ (x i)‖`. For
every `v ∈ V^C`, `‖φ v‖` is at most a constant times this last sum. -/
theorem exists_forall_sum_norm_smoothAverage_le [IsAdmissible ρ] (C : OpenSubgroup G)
    [CompactSpace (C : Subgroup G)] (hC : HasUnitProOrder k (C : Subgroup G)) {K : Set G}
    (hK : IsCompact K) :
    ∃ (d : ℕ) (x : Fin d → V) (B : ℝ), 0 ≤ B ∧ (∀ i, ∀ c ∈ C, ρ c (x i) = x i) ∧
      (∀ v, (∀ c ∈ C, ρ c v = v) → ∃ A : ℝ, 0 ≤ A ∧ ∀ φ : Dual k V, ‖φ v‖ ≤ A * ∑ i, ‖φ (x i)‖) ∧
      ∀ φ : Dual k V, ∀ g ∈ K,
        ∑ i, ‖φ (smoothAverage (ρ.comp (C : Subgroup G).subtype) hC (ρ g (x i)))‖ ≤
          B * ∑ i, ‖φ (x i)‖ := by
  set σ := ρ.comp (C : Subgroup G).subtype
  have : Module.Finite k (invariants σ) :=
    IsAdmissible.finite_invariants C (isCompact_iff_compactSpace.2 ‹_›)
  -- The sum `N w` of the coordinates of `w ∈ V^C` in a basis bounds every linear form at `w`.
  let e := finBasis k (invariants σ)
  let N (w : invariants σ) : ℝ := ∑ j, ‖e.repr w j‖
  have hN0 (w) : 0 ≤ N w := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hN (φ : Dual k V) (w : invariants σ) : ‖φ w‖ ≤ N w * ∑ j, ‖φ (e j)‖ := by
    conv_lhs => rw [← e.sum_repr w]
    rw [Submodule.coe_sum, map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖φ (e j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
  let P (g : G) (i) : invariants σ :=
    ⟨smoothAverage σ hC (ρ g (e i)), smoothAverage_apply_mem_invariants _ _ _⟩
  have hcont : Continuous fun g ↦ ∑ i, N (P g i) :=
    continuous_finsetSum _ fun i _ ↦
      ((ρ.isLocallyConstant_orbit (e i : V)).comp fun w ↦
        N ⟨smoothAverage σ hC w, smoothAverage_apply_mem_invariants _ _ _⟩).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨_, fun i ↦ e i, max B 0, le_max_right _ _, fun i c hc ↦ (e i).property ⟨c, hc⟩,
    fun v hv ↦ ⟨N ⟨v, fun c ↦ hv c c.property⟩, hN0 _, fun φ ↦ hN φ ⟨v, _⟩⟩, fun φ g hg ↦ ?_⟩
  calc _ ≤ (∑ i, N (P g i)) * ∑ j, ‖φ (e j)‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hN φ (P g i)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB g hg).trans (le_max_left _ _)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end Representation
