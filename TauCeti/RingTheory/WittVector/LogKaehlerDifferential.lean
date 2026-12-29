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
over `W(k)`. In this case, let `π` be a uniformizer of `A` with minimal polynomial `φ` over `W(k)`.
The logarithmic differentials are cyclic on `dlog π` with annihilator `(π φ'(π))`, and this ideal is
equal to `p A` exactly when `p` does not divide the ramification index, that is, when `A` is tamely
ramified over `W(k)`. The proofs apply the results of
`TauCeti.RingTheory.Kaehler.Logarithmic.TotallyRamified` to the uniformizer `p` of `W(k)`.

## Main definitions

* `TauCeti.WittVector.logKaehlerDifferentialEquiv`: if `p ≠ 0` in `A`, the isomorphism
  `ω¹ ≃ A / (π φ'(π))`.

## Main results

* `TauCeti.WittVector.annihilator_logKaehlerDifferential_le`: the annihilator is contained in `p A`.
* `TauCeti.WittVector.annihilator_logKaehlerDifferential`: the annihilator is `(π φ'(π))`.
* `TauCeti.WittVector.annihilator_logKaehlerDifferential_eq_span_iff`: if `p ≠ 0`
  in `A`, it is `p A` exactly when `p` does not divide the ramification index.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, Lemma 2.2.3 and Corollary 2.2.5.
-/

public section

open IsLocalRing Polynomial TauCeti.LogKaehlerDifferential

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {A : Type*} [CommRing A] [Algebra (WittVector p k) A] [IsDomain A]
  [_root_.IsDiscreteValuationRing A]
  (hres : Function.Surjective (algebraMap (WittVector p k) (ResidueField A)))

omit [CharP k p] [_root_.IsDiscreteValuationRing A] in
/-- If `p = 0` in a domain `A` over `W(k)`, then `W(k) → A` factors through `W(k) → k`. -/
private theorem ker_constantCoeff_le_ker_algebraMap (hp : (p : A) = 0) :
    RingHom.ker (_root_.WittVector.constantCoeff : WittVector p k →+* k) ≤
      RingHom.ker (algebraMap (WittVector p k) A) :=
  -- The square of the kernel of `W(k) → k` is contained in `(p)`, which maps to zero in `A`.
  (RingHom.ker_isPrime _).le_of_pow_le ((ker_constantCoeff_pow_succ_le 1).trans (by simp [hp]))

omit [CharP k p] [_root_.IsDiscreteValuationRing A] in
/-- If `p = 0` in a domain `A` over `W(k)`, then a nonzero element of `A` that is integral over
`W(k)` is integral over the field `k`, and so it is a unit. -/
private theorem isUnit_of_isIntegral (hp : (p : A) = 0) {x : A} (hx : x ≠ 0)
    (h : IsIntegral (WittVector p k) x) : IsUnit x := by
  let g : k →+* A := RingHom.liftOfSurjective _ (_root_.WittVector.constantCoeff_surjective p)
    ⟨algebraMap (WittVector p k) A, ker_constantCoeff_le_ker_algebraMap hp⟩
  have hg : g.comp _root_.WittVector.constantCoeff = algebraMap (WittVector p k) A :=
    RingHom.liftOfRightInverse_comp ..
  obtain ⟨f, hf, hfx⟩ := h
  let := g.toAlgebra
  refine IsIntegral.isUnit (R := k)
    ⟨f.map _root_.WittVector.constantCoeff, hf.map _, ?_⟩ hx
  rw [eval₂_map, RingHom.algebraMap_toAlgebra, hg, hfx]

include hres

/-- Let `A` be a discrete valuation ring over `W(k)`, and let `W(k)` map onto its residue field.
Then the annihilator of the logarithmic differentials of `A` over `W(k)` is contained in `p A`. -/
theorem annihilator_logKaehlerDifferential_le :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) ≤
      Ideal.span {(p : A)} := by
  have : IsLocalHom (algebraMap (WittVector p k) A) :=
    .of_forall_exists_sub_mem_maximalIdeal fun s ↦
      (hres (residue A s)).imp fun _ hr ↦ residue_eq_residue_iff.1 hr.symm
  refine (IsDiscreteValuationRing.annihilator_logKaehlerDifferential_le
    (surjective_algebraMap_residueField_iff.2 hres)).trans
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  by_cases hp : (p : A) = 0
  · rw [← IsLocalRing.ker_eq_maximalIdeal _ (_root_.WittVector.constantCoeff_surjective p)] at hx
    rw [hp, zero_dvd_iff]
    exact ker_constantCoeff_le_ker_algebraMap hp hx
  · have := perfectRing_of_surjective_algebraMap_residueField hp hres
    simpa using map_dvd (algebraMap (WittVector p k) A)
      ((IsLocalRing.mem_maximalIdeal_iff_dvd (_root_.WittVector.irreducible p).maximalIdeal_eq).mp
        hx)

section Uniformizer

variable (hp : (p : A) ≠ 0) {b : nonZeroDivisors A} (hb : Irreducible (b : A))

/-- **The logarithmic differentials of a discrete valuation ring over `W(k)`.** Let `A` be a
discrete valuation ring over `W(k)` in which `p ≠ 0`, and let `W(k)` map onto its residue field. Let
`π` be a uniformizer of `A` with minimal polynomial `φ` over `W(k)`. Then `ω¹ ≃ A / (π φ'(π))`, and
`dlog π` corresponds to `1`. -/
noncomputable def logKaehlerDifferentialEquiv :
    LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥ ≃ₗ[A]
      A ⧸ Ideal.span {(b : A) * aeval (b : A) (derivative (minpoly (WittVector p k) (b : A)))} :=
  have := perfectRing_of_surjective_algebraMap_residueField hp hres
  have := moduleFinite_of_surjective_algebraMap_residueField hp hres
  have := _root_.WittVector.faithfulSMul_of_natCast_ne_zero (k := k) hp
  IsDiscreteValuationRing.logKaehlerDifferentialEquiv
    (surjective_algebraMap_residueField_iff.2 hres) hb

@[simp]
theorem logKaehlerDifferentialEquiv_symm_mk (a : A) :
    (logKaehlerDifferentialEquiv hres hp hb).symm (Ideal.Quotient.mk _ a) =
      a • dlog (WittVector p k) (nonZeroDivisors A).subtype ⊥ (.ofMul b) := by
  simp [logKaehlerDifferentialEquiv]

@[simp]
theorem logKaehlerDifferentialEquiv_dlog :
    logKaehlerDifferentialEquiv hres hp hb
      (dlog (WittVector p k) (nonZeroDivisors A).subtype ⊥ (.ofMul b)) = 1 := by
  simp [logKaehlerDifferentialEquiv]

include hb in
/-- Let `A` be a discrete valuation ring over `W(k)`, and let `W(k)` map onto its residue field. Let
`π` be a uniformizer of `A` with minimal polynomial `φ` over `W(k)`. Then the annihilator of the
logarithmic differentials of `A` over `W(k)` is generated by `π φ'(π)`. If `p = 0` in `A`, then `π`
is not integral over `W(k)`, so that `φ = 0`, and the annihilator is zero. -/
theorem annihilator_logKaehlerDifferential :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) =
      Ideal.span
        {(b : A) * aeval (b : A) (derivative (minpoly (WittVector p k) (b : A)))} := by
  by_cases hp : (p : A) = 0
  · rw [minpoly.eq_zero fun h ↦ hb.not_isUnit (isUnit_of_isIntegral hp hb.ne_zero h),
      eq_bot_iff.mpr ((annihilator_logKaehlerDifferential_le hres).trans (by simp [hp]))]
    simp
  · rw [(logKaehlerDifferentialEquiv hres hp hb).annihilator_eq, Ideal.annihilator_quotient]

end Uniformizer

/-- **Tame ramification over `W(k)`.** Let `A` be a discrete valuation ring over `W(k)` in which
`p ≠ 0`, and let `W(k)` map onto its residue field. Then the annihilator of the logarithmic
differentials of `A` over `W(k)` equals `p A` exactly when `p` does not divide the ramification
index of `A` over `W(k)`. -/
theorem annihilator_logKaehlerDifferential_eq_span_iff (hp : (p : A) ≠ 0) :
    Module.annihilator A (LogKaehlerDifferential (WittVector p k) (nonZeroDivisors A).subtype ⊥) =
      Ideal.span {(p : A)} ↔ ¬ p ∣ (maximalIdeal A).ramificationIdx (WittVector p k) := by
  have := perfectRing_of_surjective_algebraMap_residueField hp hres
  have := moduleFinite_of_surjective_algebraMap_residueField hp hres
  have := _root_.WittVector.faithfulSMul_of_natCast_ne_zero (k := k) hp
  have : CharP (ResidueField A) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField (WittVector p k)) _).injective p
  have h := IsDiscreteValuationRing.annihilator_logKaehlerDifferential_eq_span_iff
    (surjective_algebraMap_residueField_iff.2 hres)
    (_root_.WittVector.irreducible p)
  rwa [map_natCast, isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField A) p] at h

end TauCeti.WittVector
