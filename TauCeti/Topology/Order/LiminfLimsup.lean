/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convergence of a bounded real function without rational upcrossings

A real function `u` which is bounded along a filter `l`, and which for no rational numbers `q < r`
is both frequently at most `q` and frequently at least `r` along `l`, converges along `l`
(`TauCeti.exists_tendsto_of_no_rat_upcrossings`). This is the form of Mathlib's
`tendsto_of_no_upcrossings` used by Doob's criterion for the regularity of the paths of a process.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Doob's criterion.** A real function which is bounded along a filter, and which is not both
frequently at most `q` and frequently at least `r` for any rational numbers `q < r`, converges. -/
theorem exists_tendsto_of_no_rat_upcrossings {α : Type*} {l : Filter α} {u : α → ℝ} {M : ℝ}
    (hM : ∀ᶠ x in l, |u x| ≤ M)
    (h : ∀ q r : ℚ, q < r → ¬((∃ᶠ x in l, u x ≤ q) ∧ ∃ᶠ x in l, (r : ℝ) ≤ u x)) :
    ∃ y, Tendsto u l (𝓝 y) := by
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_
    (isBoundedUnder_of_eventually_le (hM.mono fun _ hx ↦ (abs_le.1 hx).2))
    (isBoundedUnder_of_eventually_ge (hM.mono fun _ hx ↦ (abs_le.1 hx).1))
  rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ hqr ⟨hq, hr⟩
  exact h q r (Rat.cast_lt.1 hqr) ⟨hq.mono fun _ ↦ le_of_lt, hr.mono fun _ ↦ le_of_lt⟩

end TauCeti
