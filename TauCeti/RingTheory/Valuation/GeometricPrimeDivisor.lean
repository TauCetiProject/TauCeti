/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.FieldTheory.KroneckerDimension
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Prime divisors and geometric prime divisors of a field

A *prime divisor* of a field `K` is a valuation subring `O` of `K` that is a discrete valuation
ring and whose residue field has Kronecker dimension one less than `K`
(`TauCeti.kroneckerDimension`). It is *geometric* when its residue field moreover has the
characteristic of `K`, and *arithmetic* otherwise. For instance the `t`-adic valuation ring of
`ℚ(t)` is a geometric prime divisor, with residue field `ℚ`, while the `p`-adic valuation ring
`ℤ_(p)` of `ℚ`, with residue field `𝔽_p`, is not geometric. Geometric prime divisors are the
valuations that Dittmann and Pop define uniformly by first-order formulas in finitely generated
fields. The valuation rings of the places of an algebraic function field of one variable, such as
the `t`-adic one, are geometric prime divisors by `TauCeti.Place.isGeometricPrimeDivisor_integers`
in `TauCeti.FieldTheory.FunctionField.Place.PrimeDivisor`.

The characteristic condition is a condition on the constants. The residue field of a valuation
subring `O` of `K` has the characteristic of `K` exactly when `O` contains the prime subfield of
`K`, and then `O` contains every element algebraic over it, that is the constant field
`algebraicClosure (⊥ : Subfield K) K`. Thus the geometric prime divisors are the prime divisors
that are trivial on the constant field. In particular a field algebraic over its prime field,
such as `ℚ`, a number field or a finite field, has no geometric prime divisor, and the trivial
valuation subring `⊤` is never a prime divisor, as it is a field.

## Main definitions

* `ValuationSubring.IsPrimeDivisor`: a discrete valuation subring whose residue field has
  Kronecker dimension one less than the field.
* `ValuationSubring.IsGeometricPrimeDivisor`: a prime divisor whose residue field has the
  characteristic of the field.

## Main results

* `ValuationSubring.ringChar_residueField_eq_iff_bot_subset`: the residue field of `O` has the
  characteristic of `K` exactly when `O` contains the prime subfield of `K`.
* `ValuationSubring.ringChar_residueField_eq_iff_algebraicClosure_subset`: equivalently, when `O`
  contains the constant field of `K`.
* `ValuationSubring.isGeometricPrimeDivisor_iff_isPrimeDivisor_and_algebraicClosure_subset`: the
  geometric prime divisors are the prime divisors trivial on the constant field.
* `ValuationSubring.IsPrimeDivisor.ne_top`: a prime divisor is a proper valuation subring.
* `ValuationSubring.not_isGeometricPrimeDivisor_of_isAlgebraic`: a field algebraic over its prime
  field has no geometric prime divisor.
* `ValuationSubring.isPrimeDivisor_comap_iff` and
  `ValuationSubring.isGeometricPrimeDivisor_comap_iff`: field isomorphisms transport prime
  divisors and geometric prime divisors.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1.
-/

public section

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A **prime divisor** of a field `K` is a valuation subring `O` of `K` that is a discrete
valuation ring and whose residue field has Kronecker dimension one less than `K`
(Dittmann–Pop, §1). -/
structure IsPrimeDivisor (O : ValuationSubring K) : Prop where
  /-- A prime divisor is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing O
  /-- The residue field of a prime divisor has Kronecker dimension one less than the field. -/
  kroneckerDimension_residueField_add_one :
    kroneckerDimension (ResidueField O) + 1 = kroneckerDimension K

/-- A **geometric prime divisor** of a field `K` is a prime divisor whose residue field has the
characteristic of `K` (Dittmann–Pop, §1). A prime divisor that is not geometric is called
arithmetic. -/
structure IsGeometricPrimeDivisor (O : ValuationSubring K) : Prop extends O.IsPrimeDivisor where
  /-- The residue field of a geometric prime divisor has the characteristic of the field. -/
  ringChar_residueField : ringChar (ResidueField O) = ringChar K

variable {O : ValuationSubring K}

/-- A prime divisor is a discrete valuation ring whose residue field has Kronecker dimension one
less than the field. -/
theorem isPrimeDivisor_iff : O.IsPrimeDivisor ↔
    IsDiscreteValuationRing O ∧ kroneckerDimension (ResidueField O) + 1 = kroneckerDimension K :=
  ⟨fun h ↦ ⟨h.isDiscreteValuationRing, h.kroneckerDimension_residueField_add_one⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

/-- A geometric prime divisor is a discrete valuation ring whose residue field has the
characteristic of the field and Kronecker dimension one less than the field. -/
theorem isGeometricPrimeDivisor_iff : O.IsGeometricPrimeDivisor ↔
    IsDiscreteValuationRing O ∧ ringChar (ResidueField O) = ringChar K ∧
      kroneckerDimension (ResidueField O) + 1 = kroneckerDimension K :=
  ⟨fun h ↦ ⟨h.isDiscreteValuationRing, h.ringChar_residueField,
    h.kroneckerDimension_residueField_add_one⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- A geometric prime divisor is a prime divisor whose residue field has the characteristic of the
field. -/
theorem isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar : O.IsGeometricPrimeDivisor ↔
    O.IsPrimeDivisor ∧ ringChar (ResidueField O) = ringChar K :=
  ⟨fun h ↦ ⟨h.toIsPrimeDivisor, h.ringChar_residueField⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A prime divisor is a proper valuation subring: the valuation subring `⊤` is a field, so it is
not a discrete valuation ring. -/
theorem IsPrimeDivisor.ne_top (h : O.IsPrimeDivisor) : O ≠ ⊤ := by
  rintro rfl
  have := h.isDiscreteValuationRing
  exact IsDiscreteValuationRing.not_isField (⊤ : ValuationSubring K) (Field.toIsField _)

/-! ### The characteristic of the residue field and the constants -/

variable (O) in
/-- The residue field of a valuation subring `O` of `K` has the characteristic of `K` exactly
when `O` contains the prime subfield of `K`. -/
theorem ringChar_residueField_eq_iff_bot_subset :
    ringChar (ResidueField O) = ringChar K ↔ ((⊥ : Subfield K) : Set K) ⊆ O := by
  constructor
  · intro h x hx
    -- A natural number that is nonzero in `K` is a unit of `O`.
    have hnat : ∀ n : ℕ, (n : K) ≠ 0 → (n : K)⁻¹ ∈ O := fun n hn ↦ by
      rw [ne_eq, ringChar.spec, ← h, ← isUnit_natCast_iff_not_dvd,
        O.valuation_eq_one_iff] at hn
      rw [← O.valuation_le_one_iff, map_inv₀, ← map_natCast O.subtype, coe_subtype, hn, inv_one]
    -- An element of the prime subfield is a quotient of two integers.
    rw [SetLike.mem_coe, ← Subfield.closure_empty, Subfield.mem_closure_iff,
      Subring.closure_empty] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Subring.mem_bot.1 hy
    obtain ⟨b, rfl⟩ := Subring.mem_bot.1 hz
    rw [div_eq_mul_inv]
    refine O.mul_mem _ _ (intCast_mem O a) ?_
    rcases eq_or_ne (b : K) 0 with hb | hb
    · rw [hb, inv_zero]
      exact O.zero_mem
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b <;> push_cast at hb ⊢
    · exact hnat n hb
    · rw [inv_neg]
      exact O.neg_mem _ (hnat n (neg_ne_zero.mp hb))
  · intro h
    refine Nat.dvd_antisymm (ringChar.dvd ?_) ?_
    · -- The characteristic of `K` vanishes in `O`, hence in the residue field.
      have hzero : ((ringChar K : ℕ) : O) = 0 :=
        Subtype.ext (by push_cast; exact CharP.cast_eq_zero K _)
      rw [← map_natCast (residue O), hzero, map_zero]
    · -- The residue characteristic is a nonunit of `O`, so it vanishes in `K`.
      by_contra hdvd
      rw [← ringChar.spec] at hdvd
      have hmem : ((ringChar (ResidueField O) : K))⁻¹ ∈ O := h (Subfield.inv_mem _ (by simp))
      refine (mem_maximalIdeal _).1 (natCast_ringChar_mem_maximalIdeal O)
        (.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_))
      push_cast
      exact mul_inv_cancel₀ hdvd

variable (O) in
/-- The residue field of a valuation subring `O` of `K` has the characteristic of `K` exactly
when `O` contains the constant field of `K`, the elements algebraic over the prime subfield. -/
theorem ringChar_residueField_eq_iff_algebraicClosure_subset :
    ringChar (ResidueField O) = ringChar K ↔
      (algebraicClosure (⊥ : Subfield K) K : Set K) ⊆ O := by
  rw [ringChar_residueField_eq_iff_bot_subset]
  refine ⟨fun h x hx ↦ O.mem_of_isAlgebraic (fun c ↦ h c.property) (mem_algebraicClosure_iff.1 hx),
    fun h x hx ↦ h ?_⟩
  exact (algebraicClosure (⊥ : Subfield K) K).algebraMap_mem ⟨x, hx⟩

/-- A geometric prime divisor contains the constant field: its valuation is trivial on the
elements algebraic over the prime subfield. -/
theorem IsGeometricPrimeDivisor.algebraicClosure_subset (h : O.IsGeometricPrimeDivisor) :
    (algebraicClosure (⊥ : Subfield K) K : Set K) ⊆ O :=
  (ringChar_residueField_eq_iff_algebraicClosure_subset O).1 h.ringChar_residueField

/-- The geometric prime divisors are the prime divisors that contain the constant field, that is,
whose valuation is trivial on the elements algebraic over the prime subfield. -/
theorem isGeometricPrimeDivisor_iff_isPrimeDivisor_and_algebraicClosure_subset :
    O.IsGeometricPrimeDivisor ↔
      O.IsPrimeDivisor ∧ (algebraicClosure (⊥ : Subfield K) K : Set K) ⊆ O := by
  rw [isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar,
    ringChar_residueField_eq_iff_algebraicClosure_subset]

/-- A field algebraic over its prime subfield, such as `ℚ`, a number field or a finite field, has
no geometric prime divisor: a geometric prime divisor would contain every element. -/
theorem not_isGeometricPrimeDivisor_of_isAlgebraic [Algebra.IsAlgebraic (⊥ : Subfield K) K]
    (O : ValuationSubring K) : ¬ O.IsGeometricPrimeDivisor := fun h ↦
  h.toIsPrimeDivisor.ne_top <| top_unique fun x _ ↦
    h.algebraicClosure_subset (mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x))

/-! ### Transport along field isomorphisms -/

section Transport

variable {L : Type*} [Field L]

/-- A field isomorphism `e : K ≃+* L` carries prime divisors of `L` to prime divisors of `K`, and
conversely. -/
@[simp]
theorem isPrimeDivisor_comap_iff (e : K ≃+* L) {O : ValuationSubring L} :
    (O.comap (e : K →+* L)).IsPrimeDivisor ↔ O.IsPrimeDivisor := by
  let φ : O.comap (e : K →+* L) ≃+* O := e.restrict _ _ fun _ ↦ mem_comap
  have hres := (ResidueField.mapEquiv φ).lift_kroneckerDimension_eq
  have hfield := e.lift_kroneckerDimension_eq
  rw [isPrimeDivisor_iff, isPrimeDivisor_iff]
  refine and_congr ⟨fun _ ↦ IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ,
    fun _ ↦ IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ.symm⟩
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply Cardinal.lift_injective
    rw [Cardinal.lift_add, Cardinal.lift_one, ← hres, ← hfield, ← h, Cardinal.lift_add,
      Cardinal.lift_one]
  · apply Cardinal.lift_injective
    rw [Cardinal.lift_add, Cardinal.lift_one, hres, hfield, ← h, Cardinal.lift_add,
      Cardinal.lift_one]

/-- A field isomorphism `e : K ≃+* L` carries geometric prime divisors of `L` to geometric prime
divisors of `K`, and conversely. -/
@[simp]
theorem isGeometricPrimeDivisor_comap_iff (e : K ≃+* L) {O : ValuationSubring L} :
    (O.comap (e : K →+* L)).IsGeometricPrimeDivisor ↔ O.IsGeometricPrimeDivisor := by
  let φ : O.comap (e : K →+* L) ≃+* O := e.restrict _ _ fun _ ↦ mem_comap
  have hres : ringChar (ResidueField (O.comap (e : K →+* L))) = ringChar (ResidueField O) :=
    letI := (ResidueField.mapEquiv φ : ResidueField (O.comap (e : K →+* L)) →+*
      ResidueField O).toAlgebra
    Algebra.ringChar_eq _ _
  have hfield : ringChar K = ringChar L :=
    letI := (e : K →+* L).toAlgebra
    Algebra.ringChar_eq K L
  rw [isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar,
    isGeometricPrimeDivisor_iff_isPrimeDivisor_and_ringChar, isPrimeDivisor_comap_iff, hres,
    hfield]

end Transport

end ValuationSubring
