/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Kaehler.Logarithmic.DiscreteValuationRing
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Kaehler.Logarithmic.TotallyRamified
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.ResidueField
import TauCeti.RingTheory.WittVector.TotallyRamified
import TauCeti.RingTheory.WittVector.Units

/-!
# Logarithmic differentials over the Witt vectors

Let `k` be a field of characteristic `p`, and let `A` be a discrete valuation ring over `W(k)`, such
that `W(k)` maps onto the residue field of `A`. Give `A` its canonical prelog structure and `W(k)`
the trivial one. Then the annihilator of the logarithmic differentials of `A` over `W(k)` is
contained in `p A`. If `p ≠ 0` in `A`, then `k` is perfect and `A` is finite and totally ramified
over `W(k)`, and the annihilator is equal to `p A` exactly when `p` does not divide the ramification
index, that is, when `A` is tamely ramified over `W(k)`. The proofs apply the results of
`TauCeti.RingTheory.Kaehler.Logarithmic.TotallyRamified` to the uniformizer `p` of `W(k)`.

## Main results

* `TauCeti.WittVector.annihilator_logKaehlerDifferential_le`: the annihilator is contained in `p A`.
* `TauCeti.WittVector.annihilator_logKaehlerDifferential_eq_span_iff`: if `p ≠ 0`
  in `A`, it is `p A` exactly when `p` does not divide the ramification index.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, Lemma 2.2.3 and Corollary 2.2.5.
-/

public section

open IsLocalRing

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {A : Type*} [CommRing A] [Algebra (WittVector p k) A] [IsDomain A]
  [_root_.IsDiscreteValuationRing A]
  (hres : Function.Surjective (algebraMap (WittVector p k) (ResidueField A)))

include hres

/-- Let `A` be a discrete valuation ring over `W(k)`, and let `W(k)` map onto its residue field.
Then the annihilator of the logarithmic differentials of `A` over `W(k)` is contained in `p A`. -/
theorem annihilator_logKaehlerDifferential_le :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) ≤
      Ideal.span {(p : A)} := by
  have : IsLocalHom (_root_.WittVector.constantCoeff : WittVector p k →+* k) :=
    ⟨fun _ h ↦ _root_.WittVector.isUnit_iff_isUnit_coeff_zero.mpr h⟩
  have := (_root_.WittVector.constantCoeff : WittVector p k →+* k).domain_isLocalRing
  have := isLocalHom_of_surjective_algebraMap_residueField hres
  refine (IsDiscreteValuationRing.annihilator_logKaehlerDifferential_le
    (surjective_algebraMap_residueField_iff.2 hres)).trans
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  by_cases hp : (p : A) = 0
  · -- `x` is a Verschiebung `V y`, and `(V y) ^ 2 = p V(y ^ 2)` maps to zero in `A`.
    have hx0 : x.coeff 0 = 0 := by
      rwa [mem_maximalIdeal, mem_nonunits_iff, _root_.WittVector.isUnit_iff_isUnit_coeff_zero,
        isUnit_iff_ne_zero, not_not] at hx
    have hV := _root_.WittVector.eq_teichmuller_add_verschiebung_shift x
    rw [hx0, _root_.WittVector.teichmuller_zero, zero_add] at hV
    have h := congrArg (algebraMap (WittVector p k) A)
      (_root_.WittVector.verschiebung_mul_verschiebung (x.shift 1) (x.shift 1))
    rw [map_mul, map_mul, map_natCast, hp, zero_mul, mul_self_eq_zero] at h
    rw [hp, zero_dvd_iff, hV, h]
  · have := perfectRing_of_surjective_algebraMap_residueField hp hres
    rw [(_root_.WittVector.irreducible p).maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    simpa using map_dvd (algebraMap (WittVector p k) A) hx

/-- **Tame ramification over `W(k)`.** Let `A` be a discrete valuation ring over `W(k)` in which
`p ≠ 0`, and let `W(k)` map onto its residue field. Then the annihilator of the logarithmic
differentials of `A` over `W(k)` equals `p A` exactly when `p` does not divide the ramification
index of `A` over `W(k)`. -/
theorem annihilator_logKaehlerDifferential_eq_span_iff (hp : (p : A) ≠ 0) :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) =
      Ideal.span {(p : A)} ↔ ¬ p ∣ (maximalIdeal A).ramificationIdx (WittVector p k) := by
  have := perfectRing_of_surjective_algebraMap_residueField hp hres
  have := isLocalHom_of_surjective_algebraMap_residueField hres
  have := moduleFinite_of_surjective_algebraMap_residueField hp hres
  have : CharP (ResidueField A) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField (WittVector p k)) _).injective p
  have h := IsDiscreteValuationRing.annihilator_logKaehlerDifferential_eq_span_iff
    (surjective_algebraMap_residueField_iff.2 hres)
    (_root_.WittVector.irreducible p)
  rwa [map_natCast, isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField A) p] at h

end TauCeti.WittVector
