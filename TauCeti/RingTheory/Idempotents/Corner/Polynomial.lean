/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Polynomials over an idempotent corner

For any idempotent `e` of a semiring `A`, polynomials over `eAe` identify with the corner
of `A[X]` at the constant idempotent `C e`. The comparison includes coefficients into `A`.
The polynomial variable maps to `C e * X`.
Neither centrality of `e` nor commutativity of `A` is required.

This comparison allows polynomial scalar calculations over a block algebra to be used in
modules cut out by its idempotent. In particular, regularity in the polynomial ring over
the block can be transported to the corresponding polynomial corner.
-/

public section

noncomputable section

namespace IsIdempotentElem

open Polynomial

variable {A : Type*} [Semiring A] {e : A} (he : IsIdempotentElem e)

include he in
/-- A polynomial belongs to the corner at `C e` exactly when every coefficient belongs to
the corner at `e`. -/
theorem mem_corner_C_iff (p : A[X]) :
    p ∈ Subsemigroup.corner (C e) ↔
      ∀ n, p.coeff n ∈ Subsemigroup.corner e := by
  simp only [Subsemigroup.mem_corner_iff (he.map C), Subsemigroup.mem_corner_iff he]
  constructor
  · rintro ⟨hl, hr⟩ n
    exact ⟨by simpa only [coeff_C_mul] using congrArg (fun q : A[X] => q.coeff n) hl,
      by simpa only [coeff_mul_C] using congrArg (fun q : A[X] => q.coeff n) hr⟩
  · intro h
    constructor
    · ext n
      rw [coeff_C_mul]
      exact (h n).1
    · ext n
      rw [coeff_mul_C]
      exact (h n).2

private def polynomialVal (p : he.Corner[X]) : A[X] :=
  AddMonoidAlgebra.map (he.cornerValLinearMap (R := ℕ)).toAddMonoidHom p

private theorem coeff_polynomialVal (p : he.Corner[X]) (n : ℕ) :
    (he.polynomialVal p).coeff n = (p.coeff n).val := by
  simp [polynomialVal, cornerValLinearMap_apply]

private theorem polynomialVal_mul (p q : he.Corner[X]) :
    he.polynomialVal (p * q) = he.polynomialVal p * he.polynomialVal q := by
  ext n
  simp only [coeff_polynomialVal, coeff_mul, Corner.val_sum, Corner.val_mul]

private theorem polynomialVal_mem (p : he.Corner[X]) :
    he.polynomialVal p ∈ Subsemigroup.corner (C e) := by
  rw [he.mem_corner_C_iff]
  intro n
  rw [coeff_polynomialVal]
  exact (p.coeff n).property

private def polynomialLift (p : (he.map C).Corner) : he.Corner[X] :=
  AddMonoidAlgebra.map (he.compressLinearMap (R := ℕ)).toAddMonoidHom p.val

private theorem coeff_polynomialLift (p : (he.map C).Corner) (n : ℕ) :
    (he.polynomialLift p).coeff n = he.compress (p.val.coeff n) := by
  simp [polynomialLift, compressLinearMap_apply]

private theorem polynomialVal_polynomialLift (p : (he.map C).Corner) :
    he.polynomialVal (he.polynomialLift p) = p.val := by
  ext n
  rw [coeff_polynomialVal, coeff_polynomialLift]
  rw [he.val_compress]
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp
    ((he.mem_corner_C_iff p.val).mp p.property n)
  rw [hl, hr]

/-- Including the coefficients identifies polynomials over `eAe` with the corner of `A[X]`
at `C e`. This is an isomorphism of unital rings: the target's unit is `C e`. -/
def polynomialCornerRingEquiv : he.Corner[X] ≃+* (he.map C).Corner where
  toFun p := (⟨he.polynomialVal p, he.polynomialVal_mem p⟩ : (he.map C).Corner)
  invFun := he.polynomialLift
  left_inv p := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    exact (he.coeff_polynomialLift _ n).trans
      ((congrArg he.compress (he.coeff_polynomialVal p n)).trans (he.compress_val _))
  right_inv p := Subtype.ext (he.polynomialVal_polynomialLift p)
  map_add' p q := Subtype.ext (AddMonoidAlgebra.map_add _ p q)
  map_mul' p q := Subtype.ext (he.polynomialVal_mul p q)

/-- The comparison includes each coefficient into the ambient semiring. -/
@[simp]
theorem coeff_val_polynomialCornerRingEquiv (p : he.Corner[X]) (n : ℕ) :
    (he.polynomialCornerRingEquiv p).val.coeff n = (p.coeff n).val :=
  he.coeff_polynomialVal p n

/-- The inverse comparison compresses coefficients into the corner. Since its input is
already in the polynomial corner, compression fixes their underlying values. -/
theorem coeff_polynomialCornerRingEquiv_symm (p : (he.map C).Corner) (n : ℕ) :
    (he.polynomialCornerRingEquiv.symm p).coeff n = he.compress (p.val.coeff n) :=
  he.coeff_polynomialLift p n

/-- The inverse comparison reads each coefficient as an element of the original corner. -/
@[simp]
theorem val_coeff_polynomialCornerRingEquiv_symm (p : (he.map C).Corner) (n : ℕ) :
    ((he.polynomialCornerRingEquiv.symm p).coeff n).val = p.val.coeff n := by
  rw [coeff_polynomialCornerRingEquiv_symm]
  rw [he.val_compress]
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp
    ((he.mem_corner_C_iff p.val).mp p.property n)
  rw [hl, hr]

/-- Constant polynomials remain constant under the corner comparison. -/
@[simp]
theorem val_polynomialCornerRingEquiv_C (a : he.Corner) :
    (he.polynomialCornerRingEquiv (C a)).val = C a.val := by
  ext n
  simp only [coeff_val_polynomialCornerRingEquiv, coeff_C]
  split_ifs <;> simp

/-- The variable over the corner maps to the variable multiplied by the corner's unit. -/
@[simp]
theorem val_polynomialCornerRingEquiv_X :
    (he.polynomialCornerRingEquiv X).val = C e * X := by
  ext n
  simp only [coeff_val_polynomialCornerRingEquiv, coeff_X, coeff_C_mul]
  split_ifs <;> simp

/-- For a central idempotent, mapping coefficients by compression and then including them
into `A[X]` is multiplication by `C e`. This identifies compressed polynomial scalars with
their action on the corresponding block. -/
@[simp]
theorem val_polynomialCornerRingEquiv_map_compress
    (R : Type*) [CommSemiring R] [Algebra R A] (hc : IsMulCentral e) (p : A[X]) :
    (he.polynomialCornerRingEquiv (p.map (he.compressAlgHom R hc : A →+* he.Corner))).val =
      C e * p := by
  ext n
  rw [coeff_val_polynomialCornerRingEquiv, coeff_map, coeff_C_mul]
  exact he.val_compressAlgHom R hc (p.coeff n)

end IsIdempotentElem
