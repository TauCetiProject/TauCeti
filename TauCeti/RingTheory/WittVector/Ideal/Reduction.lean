/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Reduction modulo `p` of Witt ideals

For a ring `A` of characteristic `p` with surjective Frobenius (for instance a perfect ring) and a
radical ideal `I` of `A`, restricting the zeroth Witt coordinate `constantCoeff : W(A) →+* A` to
the Witt ideal `W(I) = WittVector.ideal p I` yields a surjective additive homomorphism
`WittVector.idealConstantCoeff p I : W(I) →+ I` (defined in
`TauCeti.RingTheory.WittVector.Ideal.Basic`) whose kernel is `p • W(I)`, inducing an additive
equivalence `W(I) / p W(I) ≃+ I` (`WittVector.idealQuotSMulTopPEquiv`). When `W(A)` acts on `A`
through the zeroth coordinate, `idealConstantCoeff p I` is `W(A)`-linear
(`WittVector.idealConstantCoeffLinearMap`) and a reduction modulo `p`
(`WittVector.isSMulReductionMod_idealConstantCoeffLinearMap`).

## Main definitions

* `WittVector.idealQuotSMulTopPEquiv`: for `A` of characteristic `p` with surjective Frobenius and
  a radical ideal `I` of `A`, the additive equivalence
  `QuotSMulTop (p : WittVector p A) (ideal p I) ≃+ I` sending `Submodule.Quotient.mk x` to its
  zeroth coordinate (`WittVector.idealQuotSMulTopPEquiv_mk`) and `a ∈ I` to the class of its
  Teichmüller lift (`WittVector.idealQuotSMulTopPEquiv_symm_apply`).

* `WittVector.idealConstantCoeffLinearMap`: the zeroth coordinate `W(I) → I` as a `W(A)`-linear
  map, when `W(A)` acts on `A` through the zeroth coordinate.

## Main results

* `WittVector.idealConstantCoeff_eq_zero_iff`, `WittVector.ker_idealConstantCoeff`: for `A` of
  characteristic `p` with surjective Frobenius (for instance perfect) and radical `I`, the kernel of
  `idealConstantCoeff p I` is `p • W(I)`.
* `WittVector.isSMulReductionMod_idealConstantCoeffLinearMap`: in that case the zeroth coordinate
  is a reduction modulo `p` from `W(I)` onto `I`.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
(`New.Variety.exists_isReductionMod_wittOfMaxIdeal`).
The linear form of the zeroth coordinate and its reduction statement follow the same declaration
in `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

noncomputable section

namespace WittVector

open scoped Pointwise

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

@[inherit_doc] local notation "𝕎" => WittVector p

/-- Over a ring `A` of characteristic `p` with surjective Frobenius, an element of the Witt ideal
`W(I)` of a radical ideal `I` has zero zeroth coordinate if and only if it is `p • y` for some
`y ∈ W(I)`. -/
theorem idealConstantCoeff_eq_zero_iff (hfrob : Function.Surjective (_root_.frobenius A p))
    {I : Ideal A} (hI : I.IsRadical) (x : ideal p I) :
    idealConstantCoeff p I x = 0 ↔ ∃ y : ideal p I, p • y = x := by
  constructor
  · intro hx
    have hx0 : x.val.coeff 0 = 0 := by
      simpa only [idealConstantCoeff_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (coeff_zero_eq_zero_iff_p_dvd p hfrob x.val).mp hx0
    have hyI : y ∈ ideal p I := (p_mul_mem_ideal_iff_of_isRadical hI).mp (hy ▸ x.property)
    exact ⟨⟨y, hyI⟩, Subtype.ext (by rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, ← hy])⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simpa only [idealConstantCoeff_apply, ZeroMemClass.coe_zero] using
      (coeff_zero_eq_zero_iff_p_dvd p hfrob _).mpr
        ⟨y.val, by rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]⟩

/-- Over a ring `A` of characteristic `p` with surjective Frobenius, the kernel of
`idealConstantCoeff p I` for a radical ideal `I` is the subgroup `p • W(I)`. -/
theorem ker_idealConstantCoeff (hfrob : Function.Surjective (_root_.frobenius A p)) {I : Ideal A}
    (hI : I.IsRadical) :
    (idealConstantCoeff p I).ker =
      ((p : 𝕎 A) • (⊤ : Submodule (𝕎 A) (ideal p I))).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, idealConstantCoeff_eq_zero_iff p hfrob hI,
    Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, trivial, by rw [Nat.cast_smul_eq_nsmul, hy]⟩, ?_⟩
  rintro ⟨y, -, hy⟩
  exact ⟨y, by rw [← Nat.cast_smul_eq_nsmul (𝕎 A), hy]⟩

/-- **Reduction modulo `p` of a Witt ideal.** For a ring `A` of characteristic `p` with surjective
Frobenius and a radical ideal `I` of `A`, the zeroth Witt coordinate induces an additive
equivalence `W(I) / p W(I) ≃+ I`. -/
def idealQuotSMulTopPEquiv (hfrob : Function.Surjective (_root_.frobenius A p)) (I : Ideal A)
    (hI : I.IsRadical) :
    QuotSMulTop (p : 𝕎 A) (ideal p I) ≃+ I :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_idealConstantCoeff p hfrob hI).symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse (idealConstantCoeff p I)
      (fun a ↦ ⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩)
      fun a ↦ Subtype.ext (by rw [idealConstantCoeff_apply, teichmuller_coeff_zero]))

@[simp]
theorem idealQuotSMulTopPEquiv_mk (hfrob : Function.Surjective (_root_.frobenius A p))
    (I : Ideal A) (hI : I.IsRadical) (x : ideal p I) :
    idealQuotSMulTopPEquiv p hfrob I hI (Submodule.Quotient.mk x) = idealConstantCoeff p I x :=
  (AddEquiv.trans_apply _ _ (QuotientAddGroup.mk x)).trans <| by
    rw [QuotientAddGroup.quotientAddEquivOfEq_mk,
      QuotientAddGroup.quotientKerEquivOfRightInverse_apply,
      QuotientAddGroup.kerLift_mk]

@[simp]
theorem idealQuotSMulTopPEquiv_symm_apply (hfrob : Function.Surjective (_root_.frobenius A p))
    (I : Ideal A) (hI : I.IsRadical) (a : I) :
    (idealQuotSMulTopPEquiv p hfrob I hI).symm a =
      Submodule.Quotient.mk ⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩ := by
  apply (idealQuotSMulTopPEquiv p hfrob I hI).injective
  rw [AddEquiv.apply_symm_apply, idealQuotSMulTopPEquiv_mk]
  exact Subtype.ext (by rw [idealConstantCoeff_apply, teichmuller_coeff_zero])

section LinearMap

variable [Algebra (WittVector p A) A]

omit [CharP A p] in
/-- The zeroth Witt coordinate on the Witt ideal `W(I)`, as a `W(A)`-linear map onto `I` when
`W(A)` acts on `A` through the zeroth coordinate. -/
def idealConstantCoeffLinearMap (I : Ideal A) (hA : algebraMap (𝕎 A) A = constantCoeff) :
    ideal p I →ₗ[𝕎 A] I where
  toFun := idealConstantCoeff p I
  map_add' := map_add (idealConstantCoeff p I)
  map_smul' a x := Subtype.ext <| by
    -- `a` acts on `I` through `algebraMap`, which is the zeroth coordinate by `hA`
    rw [RingHom.id_apply, ← algebraMap_smul A a (idealConstantCoeff p I x),
      idealConstantCoeff_apply, SetLike.val_smul, SetLike.val_smul, idealConstantCoeff_apply,
      smul_eq_mul, smul_eq_mul, hA, constantCoeff_apply, mul_coeff_zero]

omit [CharP A p] in
@[simp]
theorem idealConstantCoeffLinearMap_apply (I : Ideal A)
    (hA : algebraMap (𝕎 A) A = constantCoeff) (x : ideal p I) :
    idealConstantCoeffLinearMap p I hA x = idealConstantCoeff p I x :=
  (rfl)

/-- On the Witt ideal of a radical ideal, the zeroth coordinate is a reduction modulo `p`: it is
onto `I`, and its kernel is `p` times the Witt ideal. -/
theorem isSMulReductionMod_idealConstantCoeffLinearMap
    (hfrob : Function.Surjective (_root_.frobenius A p)) {I : Ideal A} (hI : I.IsRadical)
    (hA : algebraMap (𝕎 A) A = constantCoeff) :
    TauCeti.IsSMulReductionMod (p : 𝕎 A) (idealConstantCoeffLinearMap p I hA) := by
  refine (TauCeti.isSMulReductionMod_iff _ _).2 ⟨idealConstantCoeff_surjective p I, fun x ↦ ?_⟩
  have hpI : (fun y : ideal p I ↦ (p : 𝕎 A) • y) = (p • ·) :=
    funext fun y ↦ Nat.cast_smul_eq_nsmul _ p y
  rw [hpI, idealConstantCoeffLinearMap_apply]
  exact (idealConstantCoeff_eq_zero_iff p hfrob hI x).trans Set.mem_range.symm

end LinearMap

end WittVector
