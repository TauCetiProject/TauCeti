/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Pullback

import TauCeti.RingTheory.Perfectoid.Integral.RadicalQuotient

/-!
# Glueing an integral perfectoid ring along a reduced quotient

If `A` is integral perfectoid and `p ∈ √I`, the reduced quotient `A ⧸ √I` is perfect. For an
integral perfectoid ring `B` with a map to that quotient, the fibre product `A ×_{A ⧸ √I} B` is
therefore integral perfectoid (`IsIntegralPerfectoid.pullback_quotient_radical`). In particular,
one can take `I = (ϖ)` for a divisor `ϖ` of `p`, and `B` a perfect ring of characteristic `p`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Example 2.1.5.
-/

public section

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B]

/-- Glueing an integral perfectoid ring `A` to an integral perfectoid ring `B` along the reduced
quotient `A ⧸ √I` gives an integral perfectoid ring when `p ∈ √I`. -/
theorem pullback_quotient_radical {I : Ideal A} (hpI : (p : A) ∈ I.radical)
    (g : B →+* A ⧸ I.radical) : IsIntegralPerfectoid p ((Ideal.Quotient.mk I.radical).pullback g) :=
  have : IsIntegralPerfectoid p (A ⧸ I.radical) :=
    (isIntegralPerfectoid_quotient_iff_isRadical hpI).mpr I.radical_isRadical
  pullback Ideal.Quotient.mk_surjective g

end TauCeti.Perfectoid.IsIntegralPerfectoid
