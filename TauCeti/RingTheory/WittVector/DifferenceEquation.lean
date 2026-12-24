/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Difference equations for the Witt vector Frobenius

Let `k` be an algebraically closed field of characteristic `p`. A *difference polynomial*
`x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power `φ^f` of the Witt vector Frobenius is surjective on
`W(k)` as soon as some `aᵢ` is a unit, and on the fraction field `K(p, k) = W(k)[1/p]` as soon as
some `aᵢ` is nonzero. These are the cases `O = W(k)` and `π = p` of the results of
`TauCeti.RingTheory.LocalRing.DifferenceEquation` for a complete local ring with a lift of a power
of Frobenius, and of `TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation` for the fraction
field of a complete discrete valuation ring.

This is the mixed-characteristic counterpart of the surjectivity of difference polynomials in
coefficient Frobenius on Laurent series, and it is the coefficient input for splitting
extensions of finite isocrystals over `K(p, k)`.

## Main results

* `TauCeti.WittVector.surjective_sum_mul_iterate_frobenius`: over an algebraically closed
  field `k`, `x ↦ ∑ᵢ aᵢ φ^{f i}(x)` is surjective on `W(k)` when `f > 0` and some `aᵢ` is a
  unit.
* `TauCeti.WittVector.FractionRing.surjective_sum_mul_iterate_frobenius`: over an algebraically
  closed field `k`, `x ↦ ∑ᵢ aᵢ φ^{f i}(x)` is surjective on `K(p, k)` when `f > 0` and some `aᵢ`
  is nonzero.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17, for the reduction of difference equations to the residue field.
-/

public section

open Finset Function WittVector
open scoped Isocrystal

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

section AlgClosed

variable {k : Type*} [Field k] [CharP k p] [IsAlgClosed k]

/-- Over an algebraically closed field `k` of characteristic `p`, a difference polynomial
`x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power of the Witt vector Frobenius is surjective on `W(k)`
when one of its coefficients has nonzero constant coefficient, that is, is a unit. -/
theorem surjective_sum_mul_iterate_frobenius {f : ℕ} (hf : 0 < f) (s : Finset ℕ)
    (a : ℕ → WittVector p k) (ha : ∃ i ∈ s, constantCoeff (a i) ≠ 0) :
    Surjective fun x : WittVector p k => ∑ i ∈ s, a i * WittVector.frobenius^[f * i] x := by
  have h := IsLocalRing.surjective_sum_mul_iterate (O := WittVector p k)
    (φ := WittVector.frobenius ^ f) hf.ne'
    ((IsLocalRing.residue _).map_pow_endomorphism_apply residue_frobenius f)
    (WittVector.irreducible p).maximalIdeal_eq (map_natCast _ p) s a
    (ha.imp fun i hi => ⟨hi.1, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h => hi.2 <| by
      rw [← residueFieldEquiv_residue, h, map_zero]⟩)
  simpa [RingHom.coe_pow, ← iterate_mul] using h

end AlgClosed

namespace FractionRing

variable {k : Type*} [Field k] [CharP k p]

/-- Over an algebraically closed field `k` of characteristic `p`, a difference polynomial
`x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power of the Frobenius of `K(p, k)` with some nonzero
coefficient is surjective on `K(p, k)`. -/
theorem surjective_sum_mul_iterate_frobenius [IsAlgClosed k] {f : ℕ} (hf : 0 < f)
    (s : Finset ℕ) (a : ℕ → K(p, k)) (ha : ∃ i ∈ s, a i ≠ 0) :
    Surjective fun x : K(p, k) => ∑ i ∈ s, a i * (FractionRing.frobenius p k)^[f * i] x := by
  have h := IsDiscreteValuationRing.surjective_sum_mul_iterate (O := WittVector p k)
    (φ := WittVector.frobenius ^ f) (σ := (FractionRing.frobenius p k ^ f : RingAut K(p, k)))
    (f := f) (fun x => by simp [RingHom.coe_pow]) hf.ne'
    ((IsLocalRing.residue _).map_pow_endomorphism_apply residue_frobenius f)
    (WittVector.irreducible p) (map_natCast _ p) s a ha
  simpa [← iterate_mul] using h

end FractionRing

end TauCeti.WittVector
