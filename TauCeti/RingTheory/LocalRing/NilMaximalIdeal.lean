/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Local rings with a nil maximal ideal

Every prime ideal of a commutative semiring contains the nilradical. So if some maximal ideal `I`
is contained in the nilradical, then every maximal ideal contains `I` and therefore equals it:
the semiring is local with maximal ideal `I`. This applies in particular when `I` is nilpotent,
for instance to the augmentation ideal of an Artin algebra presented by nilpotent generators.

## Main results

* `Ideal.IsMaximal.isLocalRing_of_le_nilradical`: a maximal ideal contained in the nilradical
  makes the semiring local.
* `Ideal.IsMaximal.isLocalRing_of_isNilpotent`: a nilpotent maximal ideal makes the semiring
  local.

Its maximal ideal is then `I`, by `IsLocalRing.eq_maximalIdeal`.
-/

public section

namespace Ideal.IsMaximal

variable {A : Type*} [CommSemiring A] {I : Ideal A}

/-- A commutative semiring with a maximal ideal `I` contained in the nilradical is local: every
maximal ideal contains the nilradical, hence `I`, and so equals `I`. -/
theorem isLocalRing_of_le_nilradical (hI : I.IsMaximal) (h : I ≤ nilradical A) :
    IsLocalRing A :=
  .of_unique_max_ideal ⟨I, hI, fun M hM =>
    (hI.eq_of_le hM.ne_top (h.trans (nilradical_le_prime M))).symm⟩

/-- A commutative semiring with a nilpotent maximal ideal is local. -/
theorem isLocalRing_of_isNilpotent (hI : I.IsMaximal) (h : IsNilpotent I) : IsLocalRing A := by
  obtain ⟨n, hn⟩ := h
  refine hI.isLocalRing_of_le_nilradical fun x hx => ⟨n, ?_⟩
  simpa [hn] using Ideal.pow_mem_pow hx n

end Ideal.IsMaximal
