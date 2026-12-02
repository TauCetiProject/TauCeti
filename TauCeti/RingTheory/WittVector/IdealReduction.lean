/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.WittVector.Ideal

import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Reduction modulo `p` of Witt ideals

For a commutative ring `A` of characteristic `p` and a radical ideal `I` of `A`, the Witt ideal
`W(I) = WittVector.ideal p I` is saturated with respect to Frobenius and multiplication by `p`:
`frobenius x ∈ W(I) ↔ x ∈ W(I)` and `p * x ∈ W(I) ↔ x ∈ W(I)`. When `A` is moreover perfect of
characteristic `p`, restricting the zeroth Witt coordinate `constantCoeff : W(A) →+* A` to `W(I)`
yields a surjective additive homomorphism `W(I) →+ I` whose kernel is `p • W(I)`, inducing an
additive equivalence `W(I) / p W(I) ≃+ I` (`WittVector.idealQuotSMulTopPEquiv`).

## Main definitions

* `WittVector.idealConstantCoeff`: the restriction of the zeroth Witt coordinate to an additive
  homomorphism `ideal p I →+ I`.
* `WittVector.idealQuotSMulTopPEquiv`: for a perfect ring `A` of characteristic `p` and a radical
  ideal `I` of `A`, the additive equivalence `QuotSMulTop (p : WittVector p A) (ideal p I) ≃+ I`
  sending `Submodule.Quotient.mk x` to its zeroth coordinate
  (`WittVector.idealQuotSMulTopPEquiv_mk`) and `a ∈ I` to the class of its Teichmüller lift
  (`WittVector.idealQuotSMulTopPEquiv_symm_apply`).

## Main results

* `WittVector.frobenius_mem_ideal_iff_of_isRadical`,
  `WittVector.p_mul_mem_ideal_iff_of_isRadical`,
  `WittVector.p_pow_mul_mem_ideal_iff_of_isRadical`: in characteristic `p`, Frobenius and
  multiplication by `p` (or `p ^ n`) reflect membership in `W(I)` when `I` is radical.
* `WittVector.idealConstantCoeff_surjective`: `idealConstantCoeff p I` is surjective via
  Teichmüller lifts.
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

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A]

@[inherit_doc] local notation "𝕎" => WittVector p

section Radical

variable {p} [CharP A p]

/-- In characteristic `p`, Frobenius reflects membership in the Witt ideal `W(I)` whenever `I` is
a radical ideal. -/
theorem frobenius_mem_ideal_iff_of_isRadical {I : Ideal A} (hI : I.IsRadical) {x : 𝕎 A} :
    frobenius x ∈ ideal p I ↔ x ∈ ideal p I := by
  refine ⟨fun hx ↦ mem_ideal_iff.mpr fun n ↦ hI ⟨p, ?_⟩, frobenius_mem_ideal⟩
  simpa only [coeff_frobenius_charP] using mem_ideal_iff.mp hx n

/-- In characteristic `p`, multiplication by `p` reflects membership in the Witt ideal `W(I)`
whenever `I` is a radical ideal. -/
theorem p_mul_mem_ideal_iff_of_isRadical {I : Ideal A} (hI : I.IsRadical) {x : 𝕎 A} :
    (p : 𝕎 A) * x ∈ ideal p I ↔ x ∈ ideal p I := by
  rw [mul_comm, ← verschiebung_frobenius, verschiebung_mem_ideal_iff,
    frobenius_mem_ideal_iff_of_isRadical hI]

/-- In characteristic `p`, multiplication by `p ^ n` reflects membership in the Witt ideal `W(I)`
whenever `I` is a radical ideal. -/
theorem p_pow_mul_mem_ideal_iff_of_isRadical {I : Ideal A} (hI : I.IsRadical) (n : ℕ) {x : 𝕎 A} :
    (p : 𝕎 A) ^ n * x ∈ ideal p I ↔ x ∈ ideal p I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, p_mul_mem_ideal_iff_of_isRadical hI, ih]

end Radical

/-- The zeroth Witt coordinate restricted to an additive homomorphism `W(I) →+ I`. -/
def idealConstantCoeff (I : Ideal A) : ideal p I →+ I where
  toFun x := ⟨x.val.coeff 0, mem_ideal_iff.mp x.property 0⟩
  map_zero' := Subtype.ext (zero_coeff p A 0)
  map_add' x y := Subtype.ext (add_coeff_zero x.val y.val)

@[simp]
theorem idealConstantCoeff_apply (I : Ideal A) (x : ideal p I) :
    (idealConstantCoeff p I x : A) = x.val.coeff 0 := by
  rfl

/-- The zeroth Witt coordinate `W(I) →+ I` is surjective: every `a ∈ I` is lifted by its
Teichmüller representative `[a] ∈ W(I)`. -/
theorem idealConstantCoeff_surjective (I : Ideal A) :
    Function.Surjective (idealConstantCoeff p I) := fun a ↦
  ⟨⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩,
    Subtype.ext (teichmuller_coeff_zero p a.val)⟩

section Perfect

open scoped Pointwise

variable [CharP A p] [PerfectRing A p]

/-- Over a perfect ring `A` of characteristic `p`, an element of the Witt ideal `W(I)` of a
radical ideal `I` has zero zeroth coordinate if and only if it is `p • y` for some `y ∈ W(I)`. -/
theorem idealConstantCoeff_eq_zero_iff {I : Ideal A} (hI : I.IsRadical) (x : ideal p I) :
    idealConstantCoeff p I x = 0 ↔ ∃ y : ideal p I, p • y = x := by
  constructor
  · intro hx
    have hx0 : x.val.coeff 0 = 0 := congrArg Subtype.val hx
    have hker : x.val ∈ ideal p I ⊓ RingHom.ker (truncate 1) := by
      refine ⟨x.property, RingHom.mem_ker.mpr ?_⟩
      ext i
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      rw [TruncatedWittVector.coeff_zero, coeff_truncate, hi, hx0]
    obtain ⟨z, hzI, hzx⟩ := (mem_ideal_inf_ker_truncate_iff 1).mp hker
    have hV : verschiebung z = x.val := by simpa only [Function.iterate_one] using hzx
    obtain ⟨y, hyz⟩ : ∃ y : 𝕎 A, frobenius y = z :=
      ⟨(frobeniusEquiv p A).symm z, (frobeniusEquiv p A).apply_symm_apply z⟩
    have hyI : y ∈ ideal p I :=
      (frobenius_mem_ideal_iff_of_isRadical hI).mp (hyz.symm ▸ hzI)
    refine ⟨⟨y, hyI⟩, Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, mul_comm, ← verschiebung_frobenius, hyz, hV]
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    rw [idealConstantCoeff_apply, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, mul_comm,
      ← verschiebung_frobenius, verschiebung_coeff_zero, ZeroMemClass.coe_zero]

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
      fun a ↦ Subtype.ext (teichmuller_coeff_zero p a.val))

@[simp]
theorem idealQuotSMulTopPEquiv_mk (I : Ideal A) (hI : I.IsRadical) (x : ideal p I) :
    idealQuotSMulTopPEquiv p I hI (Submodule.Quotient.mk x) = idealConstantCoeff p I x := by
  exact QuotientAddGroup.kerLift_mk (idealConstantCoeff p I) x

@[simp]
theorem idealQuotSMulTopPEquiv_symm_apply (I : Ideal A) (hI : I.IsRadical) (a : I) :
    (idealQuotSMulTopPEquiv p I hI).symm a =
      Submodule.Quotient.mk ⟨teichmuller p a.val, teichmuller_mem_ideal_iff.mpr a.property⟩ := by
  apply (idealQuotSMulTopPEquiv p I hI).injective
  rw [AddEquiv.apply_symm_apply, idealQuotSMulTopPEquiv_mk]
  exact Subtype.ext (teichmuller_coeff_zero p a.val).symm

end Perfect

end WittVector
