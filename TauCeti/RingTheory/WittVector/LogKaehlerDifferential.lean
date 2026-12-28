/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Kaehler.Logarithmic.DiscreteValuationRing
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Kaehler.Logarithmic.TotallyRamified
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

/-!
# Logarithmic differentials over the Witt vectors

Let `k` be a perfect field of characteristic `p`, and let `A` be a discrete valuation ring in which
`p ≠ 0`, with a local ring homomorphism `W(k) → A` such that `W(k)` maps onto the residue field of
`A`. Then `A` is totally ramified over `W(k)`, and the results of
`TauCeti.RingTheory.Kaehler.Logarithmic.TotallyRamified` apply, with the uniformizer `p` of `W(k)`.
Give `A` its canonical prelog structure and `W(k)` the trivial one. Then the annihilator of the
logarithmic differentials of `A` over `W(k)` is contained in `p A`, with equality exactly when `p`
does not divide the ramification index, that is, when `A` is tamely ramified over `W(k)`.

## Main results

* `TauCeti.WittVector.annihilator_logKaehlerDifferential_le`: the annihilator is contained in `p A`.
* `TauCeti.WittVector.annihilator_logKaehlerDifferential_eq_span_iff`: it is `p A` exactly when `p`
  does not divide the ramification index.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, Lemma 2.2.3 and Corollary 2.2.5.
-/

public section

open IsLocalRing

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {A : Type*} [CommRing A] [Algebra (WittVector p k) A] [IsDomain A]
  [_root_.IsDiscreteValuationRing A] [IsLocalHom (algebraMap (WittVector p k) A)]
  (hp : (p : A) ≠ 0)
  (hres : Function.Surjective (algebraMap (ResidueField (WittVector p k)) (ResidueField A)))

include hp hres

/-- Let `A` be a discrete valuation ring in which `p ≠ 0`, and let `W(k)` map onto its residue
field. Then the annihilator of the logarithmic differentials of `A` over `W(k)` is contained in
`p A`. -/
theorem annihilator_logKaehlerDifferential_le :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) ≤
      Ideal.span {(p : A)} := by
  have := _root_.WittVector.faithfulSMul_of_natCast_ne_zero (k := k) hp
  simpa using IsDiscreteValuationRing.annihilator_logKaehlerDifferential_le hres
    (_root_.WittVector.irreducible p)

/-- **Tame ramification over `W(k)`.** Let `A` be a discrete valuation ring in which `p ≠ 0`, and
let `W(k)` map onto its residue field. Then the annihilator of the logarithmic differentials of `A`
over `W(k)` equals `p A` exactly when `p` does not divide the ramification index of `A` over
`W(k)`. -/
theorem annihilator_logKaehlerDifferential_eq_span_iff :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) =
      Ideal.span {(p : A)} ↔ ¬ p ∣ (maximalIdeal A).ramificationIdx (WittVector p k) := by
  have := _root_.WittVector.faithfulSMul_of_natCast_ne_zero (k := k) hp
  have : CharP (ResidueField A) p := by
    rw [charP_residueField_iff Fact.out, ← map_natCast (algebraMap (WittVector p k) A),
      mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (_root_.WittVector.irreducible p).not_isUnit
  have h := IsDiscreteValuationRing.annihilator_logKaehlerDifferential_eq_span_iff hres
    (_root_.WittVector.irreducible p)
  rwa [map_natCast, isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField A) p] at h

end TauCeti.WittVector
