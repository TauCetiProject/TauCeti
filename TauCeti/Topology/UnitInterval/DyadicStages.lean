/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.UnitInterval

/-!
# Running the stages of a deformation during the dyadic arcs

Let `f i : I → X → X` be a sequence of deformations, the stages. `unitInterval.dyadicStages f k`
runs the stages `f (k - 1), …, f 0` one after the other, the stage `f i` during the dyadic arc
`[1 / 2^(i+1), 1 / 2^i]` of the unit interval, with the time `unitInterval.dyadicArcParam i`.

If the stages of large index fix a point `x`, then `unitInterval.dyadicStages f k t x` does not
depend on `k` for `k` large (`unitInterval.dyadicStages_eq_of_le`). This defines the concatenation
of infinitely many stages, for instance of the radial pushes of the cells of a CW complex, the cells
of dimension `i` being moved by the stage `f i`.

## Main declarations

* `unitInterval.dyadicStages`: the concatenation of the first `k` stages.
* `unitInterval.dyadicStages_of_le`: it is the identity before time `1 / 2^k`, if all stages start
  at the identity.
* `unitInterval.dyadicStages_eq_of_le`: adding stages which fix a point does not change its image.
* `unitInterval.dyadicStages_of_forall_eq`, `unitInterval.dyadicStages_mem`: it fixes the points
  fixed by all stages, and preserves the sets preserved by all stages.
-/

public section

namespace unitInterval

variable {X : Type*} {f : ℕ → I → X → X}

/-- The concatenation of the stages `f 0, …, f (k - 1)`, the last one first: the stage `f i` runs
during the dyadic arc `[1 / 2^(i+1), 1 / 2^i]`. -/
noncomputable def dyadicStages (f : ℕ → I → X → X) : ℕ → I → X → X
  | 0, _, x => x
  | k + 1, t, x => dyadicStages f k t (f k (dyadicArcParam k t) x)

/-- The concatenation of no stages is the identity. -/
@[simp]
theorem dyadicStages_zero (f : ℕ → I → X → X) (t : I) (x : X) : dyadicStages f 0 t x = x :=
  (rfl)

/-- The stage of largest index is applied first. -/
theorem dyadicStages_succ (f : ℕ → I → X → X) (k : ℕ) (t : I) (x : X) :
    dyadicStages f (k + 1) t x = dyadicStages f k t (f k (dyadicArcParam k t) x) :=
  (rfl)

/-- If every stage starts at the identity, then the first `k` stages have not started before time
`1 / 2^k`. -/
theorem dyadicStages_of_le (hf : ∀ i x, f i 0 x = x) {k : ℕ} {t : I}
    (ht : (t : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹) (x : X) : dyadicStages f k t x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dyadicStages_succ, dyadicArcParam_eq_zero_iff.2 ht, hf]
    exact ih (ht.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two k.le_succ)))

/-- Adding stages which fix a point does not change the concatenation at this point. -/
theorem dyadicStages_eq_of_le {k l : ℕ} (hkl : k ≤ l) {x : X}
    (hx : ∀ i, k ≤ i → ∀ s, f i s x = x) (t : I) : dyadicStages f l t x = dyadicStages f k t x := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih => rw [dyadicStages_succ, hx l hl, ih]

/-- The concatenation of stages which all fix a point fixes this point. -/
theorem dyadicStages_of_forall_eq {x : X} (hx : ∀ i s, f i s x = x) (k : ℕ) (t : I) :
    dyadicStages f k t x = x :=
  dyadicStages_eq_of_le k.zero_le (fun i _ ↦ hx i) t

/-- A set preserved by all stages is preserved by their concatenation. -/
theorem dyadicStages_mem {S : Set X} (hS : ∀ i s, ∀ x ∈ S, f i s x ∈ S) (k : ℕ) (t : I) {x : X}
    (hx : x ∈ S) : dyadicStages f k t x ∈ S := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (hS k _ x hx)

end unitInterval
