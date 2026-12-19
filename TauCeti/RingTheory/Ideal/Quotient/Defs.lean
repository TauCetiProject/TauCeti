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
class of `1` (`TauCeti.map_quotient_mk_eq_smul_map_mk_one` and
`TauCeti.map_idealQuotient_mk_eq_smul_map_one`).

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

namespace Submodule.Quotient

variable {R : Type*} [Ring R] (J : Ideal R)

/-- Every class in the quotient by a left ideal is a multiple of the class of one. -/
theorem mk_eq_smul_mk_one (r : R) : (mk r : R ⧸ J) = r • mk 1 := by
  rw [← mk_smul, smul_eq_mul, mul_one]

/-- The class of one generates the quotient as a left module. -/
@[simp] theorem span_singleton_mk_one_eq_top : span R {(mk 1 : R ⧸ J)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := mk_surjective J y
  exact mem_span_singleton.mpr ⟨x, (mk_eq_smul_mk_one J x).symm⟩

end Submodule.Quotient

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] {J : Ideal R}

/-- A linear map out of `R ⧸ J` takes the value `r • f (Submodule.Quotient.mk 1)` at the
class of `r`. -/
theorem map_quotient_mk_eq_smul_map_mk_one {F : Type*} [FunLike F (R ⧸ J) M]
    [LinearMapClass F R (R ⧸ J) M] (f : F) (r : R) :
    f (Submodule.Quotient.mk r) = r • f (Submodule.Quotient.mk 1) := by
  rw [Submodule.Quotient.mk_eq_smul_mk_one J r, map_smul]

/-- A linear map between quotients by left ideals sending the class of `1` to the class
of `a` sends the class of `x` to the class of `x * a`. -/
theorem map_quotient_mk_eq_mk_mul {I : Ideal R} {F : Type*}
    [FunLike F (R ⧸ I) (R ⧸ J)] [LinearMapClass F R (R ⧸ I) (R ⧸ J)]
    (f : F) {a : R} (ha : f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a) (x : R) :
    f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * a) := by
  rw [map_quotient_mk_eq_smul_map_mk_one f, ha, ← Submodule.Quotient.mk_smul, smul_eq_mul]

/-- For a two-sided ideal, evaluate a linear map on a residue using the quotient ring unit. -/
theorem map_idealQuotient_mk_eq_smul_map_one [J.IsTwoSided] {F : Type*}
    [FunLike F (R ⧸ J) M] [LinearMapClass F R (R ⧸ J) M] (f : F) (r : R) :
    f (Ideal.Quotient.mk J r) = r • f 1 := by
  simpa only [Ideal.Quotient.mk_eq_mk, map_one] using
    map_quotient_mk_eq_smul_map_mk_one (J := J) f r

end TauCeti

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
