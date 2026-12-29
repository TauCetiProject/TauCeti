/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.Ring

/-!
# Elements coprime to an ideal whose quotient has a torsion unit group

Let `C` be an ideal of a commutative ring `R` such that every unit of `R ⧸ C` has finite order,
for instance because `R ⧸ C` is finite. An element `x` with `(x) + C = R` is a unit modulo `C`,
so it has finite order there: some positive power of `x` is congruent to `1` modulo `C`. Conversely,
an element with a positive power congruent to `1` modulo `C` is coprime to `C`; this direction holds
for a left ideal of any ring, with no hypothesis on the quotient. Relatedly, an element coprime to
some member of an ideal cancels modulo that ideal.

Consequently coprimality to `C` descends along any ring homomorphism `f : S →+* R`: if `f x` is
coprime to `C`, then `x` is coprime to the contraction `C.comap f`, since the inverse of `x` modulo
`C.comap f` can be taken to be a power of `x` itself. Here `S` need not be commutative, and
coprimality in `S` is taken with respect to the left ideal `span {x}`. For an order `O` in a
number field and its conductor `𝔣`, this says that an element of `O` coprime to `𝔣` in the
maximal order is already coprime to `𝔣` in `O`.

## Main results

* `Ideal.Quotient.isUnit_mk_iff`: the class of `x` is a unit modulo `C` exactly when
  `(x) + C = R`; no finiteness is needed here.
* `Ideal.mem_of_mul_mem_of_isCoprime`: an element coprime to a member of `J` cancels modulo `J`.
* `Ideal.Quotient.isUnit_mk_iff_forall_isPrime`: the class of `x` is a unit modulo `C` exactly
  when `x` lies in no prime ideal containing `C`.
* `Ideal.sup_eq_top_of_pow_sub_one_mem`: an element with a positive power congruent to `1` modulo
  a left ideal `I` of any ring is coprime to `I`.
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

/-- **An element coprime to a member of `J` cancels modulo `J`.** If `a` is coprime to some
`c ∈ J`, then `a z ∈ J` forces `z ∈ J`: writing `p a + q c = 1`, `z = p (a z) + q c z`. -/
theorem mem_of_mul_mem_of_isCoprime {T : Type*} [CommSemiring T] {J : Ideal T} {a c z : T}
    (hac : IsCoprime a c) (hc : c ∈ J) (h : a * z ∈ J) : z ∈ J := by
  obtain ⟨p, q, hpq⟩ := hac
  have hz : z = p * (a * z) + q * c * z := calc
    z = (p * a + q * c) * z := by rw [hpq, one_mul]
    _ = _ := by ring
  exact hz ▸ add_mem (mul_mem_left _ _ h) (mul_mem_right _ _ (mul_mem_left _ _ hc))

/-- The class of `x` is a unit of `R ⧸ C` exactly when `x` lies in no prime ideal containing `C`.
-/
theorem Quotient.isUnit_mk_iff_forall_isPrime {x : R} :
    IsUnit (Quotient.mk C x) ↔ ∀ p : Ideal R, p.IsPrime → C ≤ p → x ∉ p := by
  rw [Quotient.isUnit_mk_iff]
  refine ⟨fun h p hp hCp hx ↦ hp.ne_top (top_le_iff.1 (h ▸ sup_le
    ((span_singleton_le_iff_mem p).2 hx) hCp)), fun h ↦ by_contra fun hne ↦ ?_⟩
  -- a maximal ideal containing `(x) + C` is a prime containing `C` and `x`
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
  exact h m hm.isPrime (le_sup_right.trans hle)
    (hle (le_sup_left (a := span {x}) (mem_span_singleton_self x)))

/-- An element with a positive power congruent to `1` modulo a left ideal `I` is coprime to `I`:
`1 = x ^ (n - 1) * x - (x ^ n - 1)`. No commutativity or finiteness is needed. -/
theorem sup_eq_top_of_pow_sub_one_mem {I : Ideal S} {x : S} {n : ℕ} (hn : 0 < n)
    (h : x ^ n - 1 ∈ I) : span {x} ⊔ I = ⊤ := by
  refine (eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
    ⟨x ^ (n - 1) * x, mul_mem_left _ _ (mem_span_singleton_self x), -(x ^ n - 1), neg_mem h,
      ?_⟩)
  rw [← pow_succ, Nat.sub_add_cancel hn]
  abel

/-- If every unit of the quotient ring `R ⧸ C` has finite order, an element is coprime to `C`
exactly when it has a positive power congruent to `1` modulo `C`. The direction from a power
congruent to `1` needs no hypothesis on `C`: see `Ideal.sup_eq_top_of_pow_sub_one_mem`. -/
theorem exists_pow_sub_one_mem_iff_sup_eq_top (hC : IsMulTorsion (R ⧸ C)ˣ) {x : R} :
    (∃ n, 0 < n ∧ x ^ n - 1 ∈ C) ↔ span {x} ⊔ C = ⊤ := by
  refine ⟨fun ⟨n, hn, h⟩ ↦ sup_eq_top_of_pow_sub_one_mem hn h, fun hx ↦ ?_⟩
  -- The class of `x` is a unit of `R ⧸ C`, hence has finite order.
  have hu := Quotient.isUnit_mk_iff.mpr hx
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (hu.unit_spec ▸ Units.isOfFinOrder_val.mpr (hC hu.unit))
  exact ⟨n, hn, Quotient.eq.mp (by simpa using h)⟩

/-- **Coprimality descends along a ring homomorphism to an ideal whose quotient has a torsion
unit group.** If `f x` is coprime to an ideal `C` of a commutative ring and every unit of `R ⧸ C`
has finite order, then `x` is coprime to `C.comap f`. -/
theorem span_singleton_sup_comap_eq_top (hC : IsMulTorsion (R ⧸ C)ˣ) (f : S →+* R) {x : S}
    (hx : span {f x} ⊔ C = ⊤) :
    span {x} ⊔ C.comap f = ⊤ := by
  obtain ⟨n, hn, hxn⟩ := (exists_pow_sub_one_mem_iff_sup_eq_top hC).mpr hx
  -- `x ^ n - 1` lies in the contraction of `C`.
  exact sup_eq_top_of_pow_sub_one_mem hn (by simpa [mem_comap] using hxn)

end Ideal
