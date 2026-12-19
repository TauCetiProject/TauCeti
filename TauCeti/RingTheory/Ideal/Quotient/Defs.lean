/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Quotients by left and two-sided ideals

A linear map or equivalence from the quotient by a left ideal is determined by its value on the
class of `1` (`LinearMap.apply_quotient_mk_eq_smul_apply_one` and
`LinearMap.apply_idealQuotient_mk_eq_smul_apply_one`).

For a two-sided ideal `I` of a ring `R` and an element `x ∈ R`, the fibre of the quotient map
`Ideal.Quotient.mk I : R →+* R ⧸ I` over `Ideal.Quotient.mk I x` is the coset `x + I`
(`Ideal.Quotient.preimage_mk_singleton`). This specializes `Ideal.Quotient.quotient_ring_saturate`
to a single residue class without assuming commutativity of multiplication.

An element `a` is idempotent modulo `I` if and only if `a * a - a ∈ I`
(`Ideal.Quotient.isIdempotentElem_mk_iff`). In a commutative ring, two elements have the same
residue modulo the principal ideal `(a)` if and only if `a ∣ x - y`
(`Ideal.Quotient.mk_span_singleton_eq_iff_dvd`).
-/

public section

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] {J : Ideal R}

/-- A linear map out of `R ⧸ J` takes the value `r • f (Submodule.Quotient.mk 1)` at the
class of `r`. -/
theorem apply_quotient_mk_eq_smul_apply_one {F : Type*} [FunLike F (R ⧸ J) M]
    [LinearMapClass F R (R ⧸ J) M] (f : F) (r : R) :
    f (Submodule.Quotient.mk r) = r • f (Submodule.Quotient.mk 1) := by
  have hr : (Submodule.Quotient.mk r : R ⧸ J) = r • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hr, map_smul]

/-- For a two-sided ideal, evaluate a linear map on a residue using the quotient ring unit. -/
theorem apply_idealQuotient_mk_eq_smul_apply_one [J.IsTwoSided] {F : Type*}
    [FunLike F (R ⧸ J) M] [LinearMapClass F R (R ⧸ J) M] (f : F) (r : R) :
    f (Ideal.Quotient.mk J r) = r • f 1 := by
  simpa only [Ideal.Quotient.mk_eq_mk, map_one] using
    apply_quotient_mk_eq_smul_apply_one (J := J) f r

end LinearMap

namespace Ideal.Quotient

section

variable {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- The fibre of the quotient map `R →+* R ⧸ I` over the class of `x` is the coset `x + I`. -/
theorem preimage_mk_singleton (x : R) :
    mk I ⁻¹' {mk I x} = (x + ·) '' (I : Set R) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Ideal.Quotient.eq, Set.mem_image,
    SetLike.mem_coe]
  refine ⟨fun h ↦ ⟨y - x, h, add_sub_cancel x y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

variable {I} in
/-- An element is idempotent modulo a two-sided ideal `I` if and only if `a * a - a ∈ I`. -/
theorem isIdempotentElem_mk_iff {a : R} : IsIdempotentElem (mk I a) ↔ a * a - a ∈ I := by
  rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]

end

/-- Two elements of a commutative ring have the same residue modulo the principal ideal `(a)`
if and only if `a ∣ x - y`. -/
theorem mk_span_singleton_eq_iff_dvd {R : Type*} [CommRing R] {a x y : R} :
    mk (Ideal.span {a}) x = mk (Ideal.span {a}) y ↔ a ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

end Ideal.Quotient
