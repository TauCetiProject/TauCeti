/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The `δ`-structure on `ℤ_[p]`

A Frobenius lift on a ring in which `p` is a nonzerodivisor determines the `δ`-structure
(`TauCeti.DeltaRing.ofFrobeniusLift`). On `ℤ_[p]` the identity is a Frobenius lift, as
`x ^ p ≡ x` modulo `p` by Fermat's little theorem in `ℤ_[p] ⧸ (p) = ℤ/p`; the resulting `δ`-ring
is perfect.

## Main declarations

* `TauCeti.isFrobeniusLift_id_padicInt`: the identity of `ℤ_[p]` is a Frobenius lift.
* `TauCeti.instDeltaRingPadicInt`: the `δ`-structure on `ℤ_[p]` with Frobenius lift the identity.
* `TauCeti.frobenius_padicInt`, `TauCeti.isPerfect_padicInt`: its Frobenius lift is the
  identity, so it is perfect.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.3.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

/-- The identity of `ℤ_[p]` is a Frobenius lift: `x ^ p ≡ x` modulo `p`. -/
theorem isFrobeniusLift_id_padicInt : IsFrobeniusLift p (RingHom.id ℤ_[p]) := by
  refine (isFrobeniusLift_iff _).mpr fun x ↦ ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  simp [ZMod.pow_card]

/-- The `δ`-structure on `ℤ_[p]` whose Frobenius lift is the identity. -/
noncomputable instance instDeltaRingPadicInt : DeltaRing p ℤ_[p] :=
  ofFrobeniusLift PadicInt.isRegular_natCast_p _ isFrobeniusLift_id_padicInt

/-- The Frobenius lift of `ℤ_[p]` is the identity. -/
theorem frobenius_padicInt : frobenius p ℤ_[p] = RingHom.id ℤ_[p] :=
  frobenius_ofFrobeniusLift _ _ isFrobeniusLift_id_padicInt

/-- `ℤ_[p]` is a perfect `δ`-ring. -/
theorem isPerfect_padicInt : IsPerfect p ℤ_[p] := by
  rw [isPerfect_iff, frobenius_padicInt]
  exact Function.bijective_id

end TauCeti
