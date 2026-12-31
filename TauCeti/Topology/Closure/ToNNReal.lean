/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Closure

/-!
# Dense times from dense values

If the values of a family `c : ι → ℝ` are dense in an interval `(a, b)`, then the times `b - c i`
of the values in `(a, b)`, read in `ℝ≥0`, are dense in `[0, b - a]`
(`TauCeti.Icc_subset_closure_range_toNNReal_sub`). For a path parametrized by the drop of a level
function from `b`, these are the times at which the path crosses the levels `c i`.

## Main results

* `TauCeti.Icc_subset_closure_range_toNNReal_sub`: the times of dense levels are dense.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- If the values of `c` are dense in `(a, b)`, the times `b - c i` of the values in `(a, b)` are
dense in `[0, b - a]`. -/
theorem Icc_subset_closure_range_toNNReal_sub {ι : Type*} {c : ι → ℝ} {a b : ℝ}
    (hab : a < b) (hdense : Ioo a b ⊆ closure (range c)) :
    Icc 0 (b - a).toNNReal ⊆ closure (range fun i : c ⁻¹' Ioo a b ↦ (b - c i).toNNReal) := by
  intro t ht
  have hf : Continuous fun y : ℝ ↦ (b - y).toNNReal := by fun_prop
  have ht' : (t : ℝ) ≤ b - a := (Real.le_toNNReal_iff_coe_le (sub_pos.2 hab).le).1 ht.2
  have hmem : b - (t : ℝ) ∈ closure (range ((c ⁻¹' Ioo a b).domRestrict c)) := by
    refine closure_minimal (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      isClosed_closure ?_
    rw [closure_Ioo hab.ne]
    exact ⟨by linarith, by linarith [t.coe_nonneg]⟩
  have := image_closure_subset_closure_image hf (mem_image_of_mem _ hmem)
  rw [← range_comp] at this
  simpa [Function.comp_def] using this

end TauCeti
