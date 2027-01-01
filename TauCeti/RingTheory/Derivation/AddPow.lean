/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.Algebra.TrivSqZeroExt.SymmetricBimodule
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.DeltaRing.TrivSqZeroExt

/-!
# The additivity defect of `b ↦ b ^ (p - 1) • D b`

Let `p` be a prime and `D` a derivation out of a commutative ring `S`. The map
`b ↦ b ^ (p - 1) • D b` is not additive, but its failure to be additive is itself a derivative:

`(b + c) ^ (p - 1) • D (b + c) - b ^ (p - 1) • D b - c ^ (p - 1) • D c = D q`

for some `q` in `S`. One can take for `q` the divided binomial expansion
`((b + c) ^ p - b ^ p - c ^ p) / p = ∑_{0 < i < p} (p choose i) / p • b ^ i * c ^ (p - i)`, an
integral polynomial in `b` and `c`. It is the negative of the addition correction
`TauCeti.DeltaRing.addCorrection p b c` of `δ`-rings. Its derivative is computed by applying the
formula for the addition correction on a square-zero extension
(`TrivSqZeroExt.snd_addCorrection`) to the ring homomorphism `b ↦ (b, D b)`.

In characteristic `p` this is the identity that makes the inverse Cartier operator
`D b ↦ [b ^ (p - 1) D b]` additive on de Rham cohomology.

## Main results

* `Derivation.map_addCorrection`: the value of a derivation on the addition correction.
* `Derivation.exists_apply_eq_add_pow_sub_one_smul_sub`: the additivity defect of
  `b ↦ b ^ (p - 1) • D b` is the derivative of an element.

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  **244** (1957), 426–428.
* N. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §7.2.
-/

public section

open TauCeti DeltaRing

namespace Derivation

variable {R S M : Type*} [CommSemiring R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M]

/-- The value of a derivation `D` on `addCorrection p x y = (x ^ p + y ^ p - (x + y) ^ p) / p` is
`x ^ (p - 1) • D x + y ^ (p - 1) • D y - (x + y) ^ (p - 1) • D (x + y)`. -/
theorem map_addCorrection (D : Derivation R S M) (p : ℕ) [Fact p.Prime] (x y : S) :
    D (addCorrection p x y) =
      x ^ (p - 1) • D x + y ^ (p - 1) • D y - (x + y) ^ (p - 1) • D (x + y) := by
  let _ : Module Sᵐᵒᵖ M := TauCeti.TrivSqZeroExt.moduleMulOpposite S M
  have : IsCentralScalar S M := TauCeti.TrivSqZeroExt.isCentralScalar_moduleMulOpposite S M
  let g : S →ₐ[ℤ] TrivSqZeroExt S M :=
    derivationToTrivSqZeroExtEquivLift ℤ S S (D.restrictScalars ℤ)
  have h := congrArg TrivSqZeroExt.snd (DeltaRing.map_addCorrection (p := p) g x y)
  rw [TrivSqZeroExt.snd_addCorrection] at h
  simp only [g, derivationToTrivSqZeroExtEquivLift_apply_snd,
    derivationToTrivSqZeroExtEquivLift_apply_fst, Algebra.algebraMap_self_apply,
    Derivation.restrictScalars_apply] at h
  rw [h, map_add]
  module

/-- **The additivity defect of `b ↦ b ^ (p - 1) • D b` is exact.** For a prime `p`, a derivation
`D` and elements `b`, `c`, the difference
`(b + c) ^ (p - 1) • D (b + c) - b ^ (p - 1) • D b - c ^ (p - 1) • D c` is the derivative of some
element of `S`, for instance of the negative of the addition correction
(`Derivation.map_addCorrection`). -/
theorem exists_apply_eq_add_pow_sub_one_smul_sub (p : ℕ) [Fact p.Prime] (D : Derivation R S M)
    (b c : S) : ∃ q : S, D q =
      (b + c) ^ (p - 1) • D (b + c) - b ^ (p - 1) • D b - c ^ (p - 1) • D c :=
  ⟨-addCorrection p b c, by rw [map_neg, map_addCorrection]; abel⟩

end Derivation
