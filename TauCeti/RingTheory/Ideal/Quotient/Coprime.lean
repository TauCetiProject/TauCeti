/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.Torsion

/-!
# Elements coprime to an ideal whose quotient has a torsion unit group

Let `C` be an ideal of a commutative ring `R` such that every unit of `R ⧸ C` has finite order,
for instance because `R ⧸ C` is finite. An element `x` with `(x) + C = R` is a unit modulo `C`,
so it has finite order there: some positive power of `x` is congruent to `1` modulo `C`. Conversely,
an element with a positive power congruent to `1` modulo `C` is coprime to `C`.

Consequently coprimality to `C` descends along any ring homomorphism `f : S →+* R`: if `f x` is
coprime to `C`, then `x` is coprime to the contraction `C.comap f`, since the inverse of `x` modulo
`C.comap f` can be taken to be a power of `x` itself. Here `S` need not be commutative, and
coprimality in `S` is taken with respect to the left ideal `span {x}`. For an order `O` in a
number field and its conductor `𝔣`, this says that an element of `O` coprime to `𝔣` in the
maximal order is already coprime to `𝔣` in `O`.

## Main results

* `Ideal.Quotient.isUnit_mk_iff`: the class of `x` is a unit modulo `C` exactly when
  `(x) + C = R`; no finiteness is needed here.
* `Ideal.Quotient.isUnit_mk_span_singleton_iff`: the class of `b` is a unit modulo `a` exactly
  when `a` and `b` are coprime.
* `Ideal.exists_pow_sub_one_mem_iff_sup_eq_top`: if the unit group of `R ⧸ C` is torsion, an
  element is coprime to `C` exactly when it has a positive power congruent to `1` modulo `C`.
* `Ideal.span_singleton_sup_comap_eq_top`: coprimality to an ideal whose quotient has a torsion
  unit group descends along a ring homomorphism.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [Ring S] {C : Ideal R}

/-- The class of `x` is a unit of `R ⧸ C` exactly when `x` is coprime to `C`. -/
theorem Quotient.isUnit_mk_iff {x : R} : IsUnit (Quotient.mk C x) ↔ span {x} ⊔ C = ⊤ := by
  rw [eq_top_iff_one, mem_span_singleton_sup]
  constructor
  · intro hu
    -- Lift the inverse of the class of `x` to `a`; then `1 - a * x` lies in `C`.
    obtain ⟨a, ha⟩ := Quotient.mk_surjective (↑hu.unit⁻¹ : R ⧸ C)
    exact ⟨a, 1 - a * x, Quotient.eq_zero_iff_mem.mp (by simp [ha]), by ring⟩
  · rintro ⟨a, b, hb, hab⟩
    refine IsUnit.of_mul_eq_one_right (Quotient.mk C a) ?_
    simpa [Quotient.eq_zero_iff_mem.mpr hb] using congrArg (Quotient.mk C) hab

/-- The class of `b` is a unit of `R ⧸ (a)` exactly when `a` and `b` are coprime. -/
theorem Quotient.isUnit_mk_span_singleton_iff {a b : R} :
    IsUnit (Quotient.mk (span {a}) b) ↔ IsCoprime a b := by
  rw [Quotient.isUnit_mk_iff, ← isCoprime_iff_sup_eq, isCoprime_span_singleton_iff,
    isCoprime_comm]

/-- If every unit of the quotient ring `R ⧸ C` has finite order, an element is coprime to `C`
exactly when it has a positive power congruent to `1` modulo `C`. -/
theorem exists_pow_sub_one_mem_iff_sup_eq_top (hC : IsMulTorsion (R ⧸ C)ˣ) {x : R} :
    (∃ n, 0 < n ∧ x ^ n - 1 ∈ C) ↔ span {x} ⊔ C = ⊤ := by
  -- Both sides say that the class of `x` has finite order in `R ⧸ C`.
  have hx : IsOfFinOrder (Quotient.mk C x) ↔ IsUnit (Quotient.mk C x) :=
    ⟨IsOfFinOrder.isUnit, fun hu ↦ hu.unit_spec ▸ Units.isOfFinOrder_val.mpr (hC hu.unit)⟩
  rw [← Quotient.isUnit_mk_iff, ← hx, isOfFinOrder_iff_pow_eq_one]
  simp [← Quotient.eq_zero_iff_mem, sub_eq_zero]

/-- **Coprimality descends along a ring homomorphism to an ideal whose quotient has a torsion
unit group.** If `f x` is coprime to an ideal `C` of a commutative ring and every unit of `R ⧸ C`
has finite order, then `x` is coprime to `C.comap f`. -/
theorem span_singleton_sup_comap_eq_top (hC : IsMulTorsion (R ⧸ C)ˣ) (f : S →+* R) {x : S}
    (hx : span {f x} ⊔ C = ⊤) :
    span {x} ⊔ C.comap f = ⊤ := by
  obtain ⟨n, hn, hxn⟩ := (exists_pow_sub_one_mem_iff_sup_eq_top hC).mpr hx
  -- `1 = x ^ (n - 1) * x - (x ^ n - 1)`, where `x ^ n - 1` lies in the contraction of `C`.
  refine (eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨x ^ (n - 1) * x, mul_mem_left _ _ (mem_span_singleton_self x), -(x ^ n - 1),
      neg_mem (by simpa [mem_comap] using hxn), ?_⟩)
  rw [← pow_succ, Nat.sub_add_cancel hn]
  abel

end Ideal
