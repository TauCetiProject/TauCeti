/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.WittVector.Ideal.Basic

/-!
# Reduction modulo `p` of Witt ideals

For a perfect ring `A` of characteristic `p` and a radical ideal `I` of `A`, restricting the zeroth
Witt coordinate `constantCoeff : W(A) →+* A` to the Witt ideal `W(I) = WittVector.ideal p I` yields
a surjective additive homomorphism `WittVector.idealConstantCoeff p I : W(I) →+ I` (defined in
`TauCeti.RingTheory.WittVector.Ideal.Basic`) whose kernel is `p • W(I)`, inducing an additive
equivalence `W(I) / p W(I) ≃+ I` (`WittVector.idealQuotSMulTopPEquiv`).

## Main definitions

* `WittVector.idealQuotSMulTopPEquiv`: for a perfect ring `A` of characteristic `p` and a radical
  ideal `I` of `A`, the additive equivalence `QuotSMulTop (p : WittVector p A) (ideal p I) ≃+ I`
  sending `Submodule.Quotient.mk x` to its zeroth coordinate
  (`WittVector.idealQuotSMulTopPEquiv_mk`) and `a ∈ I` to the class of its Teichmüller lift
  (`WittVector.idealQuotSMulTopPEquiv_symm_apply`).

## Main results

* `WittVector.idealConstantCoeff_eq_zero_iff`, `WittVector.ker_idealConstantCoeff`: for perfect
  `A` of characteristic `p` and radical `I`, the kernel of `idealConstantCoeff p I` is `p • W(I)`.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
(`New.Variety.exists_isReductionMod_wittOfMaxIdeal`).
-/

public section

noncomputable section

namespace WittVector

open scoped Pointwise

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]

@[inherit_doc] local notation "𝕎" => WittVector p

/-- Over a perfect ring `A` of characteristic `p`, an element of the Witt ideal `W(I)` of a
radical ideal `I` has zero zeroth coordinate if and only if it is `p • y` for some `y ∈ W(I)`. -/
theorem idealConstantCoeff_eq_zero_iff {I : Ideal A} (hI : I.IsRadical) (x : ideal p I) :
    idealConstantCoeff p I x = 0 ↔ ∃ y : ideal p I, p • y = x := by
  constructor
  · intro hx
    have hx0 : x.val.coeff 0 = 0 := by
      simpa only [idealConstantCoeff_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val hx
    obtain ⟨y, hy⟩ :=
      Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero x.val).mpr hx0)
    have hyI : y ∈ ideal p I := (p_mul_mem_ideal_iff_of_isRadical hI).mp (hy ▸ x.property)
    exact ⟨⟨y, hyI⟩, Subtype.ext (by rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, ← hy])⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    have hmem : (p • y : ideal p I).val ∈ Ideal.span {(p : 𝕎 A)} :=
      Ideal.mem_span_singleton.mpr ⟨y.val, by rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]⟩
    simpa only [idealConstantCoeff_apply, ZeroMemClass.coe_zero] using
      (mem_span_p_iff_coeff_zero_eq_zero _).mp hmem

/-- Over a perfect ring `A` of characteristic `p`, the kernel of `idealConstantCoeff p I` for a
radical ideal `I` is the subgroup `p • W(I)`. -/
theorem ker_idealConstantCoeff {I : Ideal A} (hI : I.IsRadical) :
    (idealConstantCoeff p I).ker =
      ((p : 𝕎 A) • (⊤ : Submodule (𝕎 A) (ideal p I))).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, idealConstantCoeff_eq_zero_iff p hI, Submodule.mem_toAddSubgroup,
    Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, trivial, by rw [Nat.cast_smul_eq_nsmul, hy]⟩, ?_⟩
  rintro ⟨y, -, hy⟩
  exact ⟨y, by rw [← Nat.cast_smul_eq_nsmul (𝕎 A), hy]⟩

/-- **Reduction modulo `p` of a Witt ideal.** For a perfect ring `A` of characteristic `p` and a
radical ideal `I` of `A`, the zeroth Witt coordinate induces an additive equivalence
`W(I) / p W(I) ≃+ I`. -/
def idealQuotSMulTopPEquiv (I : Ideal A) (hI : I.IsRadical) :
    QuotSMulTop (p : 𝕎 A) (ideal p I) ≃+ I :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_idealConstantCoeff p hI).symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse (idealConstantCoeff p I)
      (fun a ↦ ⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩)
      fun a ↦ Subtype.ext (by rw [idealConstantCoeff_apply, teichmuller_coeff_zero]))

@[simp]
theorem idealQuotSMulTopPEquiv_mk (I : Ideal A) (hI : I.IsRadical) (x : ideal p I) :
    idealQuotSMulTopPEquiv p I hI (Submodule.Quotient.mk x) = idealConstantCoeff p I x :=
  (AddEquiv.trans_apply _ _ (QuotientAddGroup.mk x)).trans <| by
    rw [QuotientAddGroup.quotientAddEquivOfEq_mk,
      QuotientAddGroup.quotientKerEquivOfRightInverse_apply,
      QuotientAddGroup.kerLift_mk]

@[simp]
theorem idealQuotSMulTopPEquiv_symm_apply (I : Ideal A) (hI : I.IsRadical) (a : I) :
    (idealQuotSMulTopPEquiv p I hI).symm a =
      Submodule.Quotient.mk ⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩ := by
  apply (idealQuotSMulTopPEquiv p I hI).injective
  rw [AddEquiv.apply_symm_apply, idealQuotSMulTopPEquiv_mk]
  exact Subtype.ext (by rw [idealConstantCoeff_apply, teichmuller_coeff_zero])

end WittVector
