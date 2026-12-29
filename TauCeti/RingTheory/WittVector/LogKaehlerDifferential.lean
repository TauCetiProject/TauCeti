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
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.WittVector.Ideal.ConstantCoeff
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
  have : IsLocalHom (algebraMap (WittVector p k) A) :=
    .of_forall_exists_sub_mem_maximalIdeal fun s ↦
      (hres (residue A s)).imp fun _ hr ↦ residue_eq_residue_iff.1 hr.symm
  refine (IsDiscreteValuationRing.annihilator_logKaehlerDifferential_le
    (surjective_algebraMap_residueField_iff.2 hres)).trans
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  by_cases hp : (p : A) = 0
  · -- The square of the kernel of `W(k) → k` is contained in `(p)`, which maps to zero in `A`.
    have hker : RingHom.ker (_root_.WittVector.constantCoeff : WittVector p k →+* k) ≤
        RingHom.ker (algebraMap (WittVector p k) A) :=
      (RingHom.ker_isPrime _).le_of_pow_le ((ker_constantCoeff_pow_succ_le 1).trans (by simp [hp]))
    rw [← IsLocalRing.ker_eq_maximalIdeal _ (_root_.WittVector.constantCoeff_surjective p)] at hx
    rw [hp, zero_dvd_iff]
    exact hker hx
  · have := perfectRing_of_surjective_algebraMap_residueField hp hres
    simpa using map_dvd (algebraMap (WittVector p k) A)
      ((IsLocalRing.mem_maximalIdeal_iff_dvd (_root_.WittVector.irreducible p).maximalIdeal_eq).mp
        hx)

/-- **Tame ramification over `W(k)`.** Let `A` be a discrete valuation ring over `W(k)` in which
`p ≠ 0`, and let `W(k)` map onto its residue field. Then the annihilator of the logarithmic
differentials of `A` over `W(k)` equals `p A` exactly when `p` does not divide the ramification
index of `A` over `W(k)`. -/
theorem annihilator_logKaehlerDifferential_eq_span_iff (hp : (p : A) ≠ 0) :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) =
      Ideal.span {(p : A)} ↔ ¬ p ∣ (maximalIdeal A).ramificationIdx (WittVector p k) := by
  have := perfectRing_of_surjective_algebraMap_residueField hp hres
  have : IsLocalHom (algebraMap (WittVector p k) A) :=
    .of_forall_exists_sub_mem_maximalIdeal fun s ↦
      (hres (residue A s)).imp fun _ hr ↦ residue_eq_residue_iff.1 hr.symm
  have := moduleFinite_of_surjective_algebraMap_residueField hp hres
  have : CharP (ResidueField A) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField (WittVector p k)) _).injective p
  have h := IsDiscreteValuationRing.annihilator_logKaehlerDifferential_eq_span_iff
    (surjective_algebraMap_residueField_iff.2 hres)
    (_root_.WittVector.irreducible p)
  rwa [map_natCast, isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField A) p] at h

end TauCeti.WittVector
