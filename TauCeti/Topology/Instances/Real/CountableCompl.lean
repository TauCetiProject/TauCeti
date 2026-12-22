/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Intervals of the line with countably many points removed

The complement of a countable subset of `ℝ` is dense. In particular, an open interval `(a, b)`
with countably many points removed is dense in the closed interval `[a, b]`. This lets a function
given off finitely many exceptional points of `(a, b)`, such as the cuts of a piecewise smooth
function, be studied through its limits at every point of `[a, b]`.

## Main results

* `TauCeti.Icc_subset_closure_Ioo_diff`: `[a, b] ⊆ closure ((a, b) \ N)` for `a < b` and a
  countable set `N`.
* `TauCeti.Icc_subset_closure_pi_Ioo_diff`: the same for a box in `ι → ℝ`, with countably many
  points removed in each coordinate.
-/

public section

open Set

namespace TauCeti

/-- The points of `(a, b)` off a countable set are dense in `[a, b]`. -/
theorem Icc_subset_closure_Ioo_diff {a b : ℝ} {N : Set ℝ} (hN : N.Countable) (h : a < b) :
    Icc a b ⊆ closure (Ioo a b \ N) := by
  rw [← closure_Ioo h.ne, sdiff_eq]
  exact closure_minimal ((hN.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
    isClosed_closure

/-- The points of the open box `(a, b)` in `ι → ℝ` whose coordinates avoid countable sets `N i`
are dense in the closed box `[a, b]`. -/
theorem Icc_subset_closure_pi_Ioo_diff {ι : Type*} {a b : ι → ℝ} {N : ι → Set ℝ}
    (hN : ∀ i, (N i).Countable) (h : ∀ i, a i < b i) :
    Icc a b ⊆ closure (univ.pi fun i ↦ Ioo (a i) (b i) \ N i) := by
  rw [closure_pi_set, ← pi_univ_Icc]
  exact pi_mono fun i _ ↦ Icc_subset_closure_Ioo_diff (hN i) (h i)

end TauCeti
