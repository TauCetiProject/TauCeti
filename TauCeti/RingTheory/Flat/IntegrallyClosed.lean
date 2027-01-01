/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral closedness descends along faithfully flat maps

If `A → B` is faithfully flat and `B` is integrally closed, then `A` is integrally closed. This is
the case of `TauCeti.IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd` in which nonzerodivisors
are preserved by flatness and divisibility is reflected by faithful flatness
(`TauCeti.algebraMap_dvd_algebraMap_iff_of_faithfullyFlat`).

## Main results

* `TauCeti.IsIntegrallyClosed.of_faithfullyFlat`: if `B` is integrally closed and
  faithfully flat over `A`, then `A` is integrally closed.

## References

* [Stacks Project, Lemma 10.164.3](https://stacks.math.columbia.edu/tag/033G), of which
  `TauCeti.IsIntegrallyClosed.of_faithfullyFlat` is a variant for integral closedness in the total
  ring of fractions.
-/

public section

namespace TauCeti

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- **Integral closedness descends along faithfully flat maps.** If `B` is integrally closed and
faithfully flat over `A`, then `A` is integrally closed. This is a variant of Stacks,
Lemma 10.164.3 (033G), with `normal ring` replaced by integral closedness in the total ring of
fractions. -/
@[stacks 033G "with integrally closed in the total ring of fractions in place of normal"]
theorem IsIntegrallyClosed.of_faithfullyFlat [IsIntegrallyClosed B] : IsIntegrallyClosed A :=
  IsIntegrallyClosed.of_forall_dvd_of_algebraMap_dvd (A := B)
    (fun _ hb ↦ Submonoid.mem_comap.mpr (Module.Flat.algebraMap_mem_nonZeroDivisors hb))
    fun _ ↦ algebraMap_dvd_algebraMap_iff_of_faithfullyFlat.mp

end TauCeti
