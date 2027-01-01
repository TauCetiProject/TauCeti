/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Order.Filter.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Separated germs along a filter

Let `A i` be a family of commutative rings, `ϖ i ∈ A i`, and let `l` be a filter on the index type.
The families `s ∈ ∏ A i` such that, for every `n`, the power `ϖ i ^ n` divides `s i` eventually
along `l` form an ideal. The quotient `TauCeti.AdicGerm l ϖ` of `∏ A i` by this ideal is the largest
`(ϖ i)`-adically separated quotient of the ring of germs of such families along `l`. For an
ultrafilter `l` it is the separated quotient of the ultraproduct of the `A i`.

Divisibility by powers of the class of `(ϖ i)` can be tested eventually along `l`. So the ring of
separated germs is adically complete if all `A i` are.

## Main definitions

* `TauCeti.adicGermIdeal`: the ideal of the families which are divisible by every power of `ϖ`
  eventually along `l`.
* `TauCeti.AdicGerm`: the quotient of the product by this ideal.

## Main results

* `TauCeti.AdicGerm.mk_pow_dvd_mk_iff`: divisibility by powers of the class of `ϖ`.
* `TauCeti.AdicGerm.isAdicComplete`: the ring of separated germs is adically complete.
-/

public section

open Filter Ideal
open scoped nonZeroDivisors

namespace TauCeti

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] (l : Filter ι) (ϖ : ∀ i, A i)

/-- The ideal of the families `s` in `∏ A i` such that every power `ϖ i ^ n` divides `s i`
eventually along the filter `l`. -/
def adicGermIdeal : Ideal (∀ i, A i) where
  carrier := {s | ∀ n : ℕ, ∀ᶠ i in l, ϖ i ^ n ∣ s i}
  add_mem' hs ht n := by filter_upwards [hs n, ht n] with i using dvd_add
  zero_mem' n := .of_forall fun i ↦ dvd_zero _
  smul_mem' c s hs n := by filter_upwards [hs n] with i h using h.mul_left _

variable {l ϖ}

/-- Membership in `adicGermIdeal`. -/
theorem mem_adicGermIdeal_iff {s : ∀ i, A i} :
    s ∈ adicGermIdeal l ϖ ↔ ∀ n : ℕ, ∀ᶠ i in l, ϖ i ^ n ∣ s i := .rfl

variable (l ϖ) in
/-- The ring of separated germs of the family `A i` along the filter `l`: the quotient of `∏ A i` by
the families that are divisible by every power of `ϖ` eventually along `l`. -/
abbrev AdicGerm : Type _ := (∀ i, A i) ⧸ adicGermIdeal l ϖ

namespace AdicGerm

/-- Families that agree eventually along `l` have the same separated germ. -/
theorem mk_eq_mk_of_eventuallyEq {s t : ∀ i, A i} (h : ∀ᶠ i in l, s i = t i) :
    Ideal.Quotient.mk (adicGermIdeal l ϖ) s = Ideal.Quotient.mk _ t :=
  Ideal.Quotient.eq.2 fun n ↦ h.mono fun i hi ↦ by simp [hi]

/-- If `s i` divides `t i` eventually along `l`, the germ of `s` divides the germ of `t`. -/
theorem mk_dvd_mk_of_eventually {s t : ∀ i, A i} (h : ∀ᶠ i in l, s i ∣ t i) :
    Ideal.Quotient.mk (adicGermIdeal l ϖ) s ∣ Ideal.Quotient.mk _ t := by
  classical
  refine ⟨Ideal.Quotient.mk _ fun i ↦ if hi : s i ∣ t i then hi.choose else 0, ?_⟩
  rw [← map_mul]
  refine mk_eq_mk_of_eventuallyEq (h.mono fun i hi ↦ ?_)
  rw [Pi.mul_apply, dite_eq_left hi]
  exact hi.choose_spec

/-- The `n`-th power of the germ of `ϖ` divides the germ of `s` exactly when `ϖ i ^ n` divides `s i`
eventually along `l`. -/
theorem mk_pow_dvd_mk_iff {s : ∀ i, A i} {n : ℕ} :
    Ideal.Quotient.mk (adicGermIdeal l ϖ) ϖ ^ n ∣ Ideal.Quotient.mk _ s ↔
      ∀ᶠ i in l, ϖ i ^ n ∣ s i := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq] at hc
    filter_upwards [hc n] with i hi
    exact (dvd_sub_left ⟨c i, rfl⟩).1 hi
  · rw [← map_pow]
    exact mk_dvd_mk_of_eventually h

/-- The germ of `ϖ` is a nonzerodivisor if `ϖ i` is one eventually along `l`. -/
theorem mk_mem_nonZeroDivisors (h : ∀ᶠ i in l, ϖ i ∈ (A i)⁰) :
    Ideal.Quotient.mk (adicGermIdeal l ϖ) ϖ ∈ (AdicGerm l ϖ)⁰ := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  refine Ideal.Quotient.eq_zero_iff_mem.2 fun n ↦ ?_
  filter_upwards [h, hx (n + 1)] with i hi hs
  obtain ⟨c, hc⟩ := hs
  refine ⟨c, (mul_cancel_right_mem_nonZeroDivisors hi).1 ?_⟩
  rw [Pi.mul_apply] at hc
  rw [hc, pow_succ, mul_right_comm]

/-- The germ of `ϖ` is not a unit if `ϖ i` is not a unit eventually along `l`. -/
theorem not_isUnit_mk [l.NeBot] (h : ∀ᶠ i in l, ¬IsUnit (ϖ i)) :
    ¬IsUnit (Ideal.Quotient.mk (adicGermIdeal l ϖ) ϖ) := fun hu ↦ by
  have h1 : ∀ᶠ i in l, ϖ i ^ 1 ∣ (1 : ∀ i, A i) i :=
    mk_pow_dvd_mk_iff.1 (by simpa using isUnit_iff_dvd_one.1 hu)
  obtain ⟨i, hi, hi'⟩ := (h.and h1).exists
  exact hi (isUnit_iff_dvd_one.2 (by simpa using hi'))

/-- The ring of separated germs is not zero if `l` is a proper filter and `ϖ i` is not a unit
eventually along `l`. -/
theorem nontrivial [l.NeBot] (h : ∀ᶠ i in l, ¬IsUnit (ϖ i)) : Nontrivial (AdicGerm l ϖ) :=
  not_subsingleton_iff_nontrivial.1 fun _ ↦ not_isUnit_mk h (isUnit_of_subsingleton _)

/-- The ring of separated germs is adically separated, without any assumption on the `A i`. -/
instance isHausdorff : IsHausdorff (span {Ideal.Quotient.mk (adicGermIdeal l ϖ) ϖ})
    (AdicGerm l ϖ) := by
  refine IsHausdorff.span_singleton_iff_forall_pow_dvd.2 fun x hx ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.2 fun n ↦ mk_pow_dvd_mk_iff.1 (hx n)

/-- The ring of separated germs is adically complete if the `A i` are. -/
instance isAdicComplete [∀ i, IsAdicComplete (span {ϖ i}) (A i)] :
    IsAdicComplete (span {Ideal.Quotient.mk (adicGermIdeal l ϖ) ϖ}) (AdicGerm l ϖ) := by
  have := IsAdicComplete.pi_span_singleton ϖ
  have h : IsPrecomplete (span {ϖ}) (AdicGerm l ϖ) :=
    .of_surjective _ (Submodule.mkQ (adicGermIdeal l ϖ)) (Submodule.mkQ_surjective _)
  exact { toIsPrecomplete := (IsPrecomplete.span_algebraMap_iff (S := AdicGerm l ϖ) ϖ).2 h }

section Algebra

variable {R : Type*} [CommRing R] [∀ i, Algebra R (A i)]

/-- If the `A i` are algebras over `R`, the structure map of the ring of separated germs sends `r`
to the germ of the constant family `r`. -/
theorem algebraMap_apply (r : R) :
    algebraMap R (AdicGerm l ϖ) r = Ideal.Quotient.mk _ fun i ↦ algebraMap R (A i) r := rfl

/-- If the `A i` are `r`-adically complete algebras over `R`, for an element `r ∈ R`, then their
ring of separated germs for the constant family `r` is `r`-adically complete. -/
theorem isAdicComplete_algebraMap (r : R)
    [∀ i, IsAdicComplete (span {algebraMap R (A i) r}) (A i)] :
    IsAdicComplete (span {r}) (AdicGerm l fun i ↦ algebraMap R (A i) r) := by
  rw [← IsAdicComplete.span_algebraMap_iff (S := AdicGerm l fun i ↦ algebraMap R (A i) r),
    algebraMap_apply]
  infer_instance

end Algebra

end AdicGerm

end TauCeti
