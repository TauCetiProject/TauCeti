/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# The `δ`-structure on `W(k)` for a perfect ring `k`

A Frobenius lift on a ring in which `p` is a nonzerodivisor determines the `δ`-structure
(`TauCeti.DeltaRing.ofFrobeniusLift`). On `W(k)`, for a perfect ring `k` of characteristic `p`,
the Witt vector Frobenius is a Frobenius lift (`WittVector.isFrobeniusLift_frobenius`) and `p` is
a nonzerodivisor (`WittVector.p_mem_nonZeroDivisors`); the resulting `δ`-ring is perfect, since
the Witt vector Frobenius is bijective.

## Main declarations

* `TauCeti.instDeltaRingWittVector`: the `δ`-structure on `W(k)` with Frobenius lift the Witt
  vector Frobenius.
* `TauCeti.frobenius_wittVector`, `TauCeti.isPerfect_wittVector`: its Frobenius lift is the Witt
  vector Frobenius, so it is perfect.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.3.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The `δ`-structure on `W(k)` whose Frobenius lift is the Witt vector Frobenius. -/
noncomputable instance instDeltaRingWittVector : DeltaRing p (WittVector p k) :=
  ofFrobeniusLift (isRegular_iff_mem_nonZeroDivisors.mpr WittVector.p_mem_nonZeroDivisors) _
    (WittVector.isFrobeniusLift_frobenius p k)

/-- The Frobenius lift of `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector : frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_ofFrobeniusLift _ _ (WittVector.isFrobeniusLift_frobenius p k)

/-- `W(k)` is a perfect `δ`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

end TauCeti
