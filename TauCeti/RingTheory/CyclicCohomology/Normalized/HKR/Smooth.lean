/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Formality
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Comparison
import TauCeti.RingTheory.HochschildHomology.HKR.Smooth

/-!
# The normalized Hochschild homology of smooth algebras, and formality

Let `A` be a commutative `k`-algebra. The antisymmetrization map `εₙ` from differential forms to
Hochschild homology is defined both on the Hochschild complex
(`TauCeti.formsToHochschildCommHomology`) and on the normalized complex on which Connes' operator
acts (`TauCeti.normalizedHochschildChains.hkrAntisymmetrization`), and one map is bijective exactly
when the other is (`TauCeti.normalizedHochschildChains.hkrAntisymmetrization_bijective_iff`). Hence
the Hochschild–Kostant–Rosenberg theorem for smooth algebras holds on normalized chains, over every
commutative ring `k`.

If moreover `k` is a `ℚ`-algebra, the morphism `μ_n = π_n / n!` from the Hochschild mixed complex of
`A` to the de Rham mixed complex `(Ω^•, 0, d)` is a quasi-isomorphism: the Hochschild mixed complex
of a smooth algebra is formal. In particular
`TauCeti.normalizedHochschildChains.cyclicHomologyDeRhamIso` applies to smooth algebras and computes
their cyclic homology as `HC_n(A/k) ≅ Ωⁿ / dΩⁿ⁻¹ ⊕ H^{n - 2}_dR(A/k) ⊕ H^{n - 4}_dR(A/k) ⊕ ⋯`.

## Main results

* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization_bijective`: `ε_n` is bijective for
  smooth algebras.
* `TauCeti.normalizedHochschildChains.quasiIso_hkrMixedMap`: formality of the Hochschild mixed
  complex of a smooth algebra over a `ℚ`-algebra.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, §2.
-/

public section

open Function

namespace TauCeti

universe u

namespace normalizedHochschildChains

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- **The Hochschild–Kostant–Rosenberg theorem on normalized chains**: for a smooth algebra `A` over
a commutative ring `k`, the antisymmetrization map `ε_n : Ωⁿ → HH_n(A/k)` is bijective in every
degree. -/
theorem hkrAntisymmetrization_bijective (n : ℕ) : Bijective (hkrAntisymmetrization k A n) :=
  hkrAntisymmetrization_bijective_iff.2 (formsToHochschildCommHomology_bijective k A n)

/-- **Formality of the Hochschild mixed complex of a smooth algebra** over a `ℚ`-algebra `k`: the
scaled HKR projections `μ_n = π_n / n!` are a quasi-isomorphism from the normalized Hochschild mixed
complex of `A` to the de Rham mixed complex `(Ω^•, 0, d)`. -/
theorem quasiIso_hkrMixedMap [Algebra ℚ k] : MixedComplex.quasiIso _ (hkrMixedMap k A) :=
  (quasiIso_hkrMixedMap_iff k A).2 (hkrAntisymmetrization_bijective k A)

end normalizedHochschildChains

end TauCeti
