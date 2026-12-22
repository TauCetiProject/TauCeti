/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Associated elements congruent modulo the Jacobson radical

If `z` lies in the Jacobson radical of a ring and `y ≡ x` modulo `x z`, then `x` and
`y` are associated: `y = x (1 + z c)`, and `1 + z c` is a unit. A typical use is an element `x`
of the Jacobson radical and `y ≡ x` modulo `x ^ n` with `n ≥ 2`, taking `z = x ^ (n - 1)`.

## Main results

* `TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson`: `x * z ∣ y - x` with `z` in the Jacobson
  radical makes `x` and `y` associated.
-/

public section

namespace TauCeti

/-- If `z` lies in the Jacobson radical and `x * z ∣ y - x`, then `x` and `y` are associated:
`y = x (1 + z c)`, and `1 + z c` is a unit. -/
theorem associated_of_mul_dvd_sub_of_mem_jacobson {R : Type*} [Ring R] {x y z : R}
    (hz : z ∈ Ring.jacobson R) (h : x * z ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hz c).unit, ?_⟩
  rw [IsUnit.unit_spec, mul_add, mul_one, ← mul_assoc, ← hc, add_sub_cancel]

end TauCeti

/-- In a commutative ring, if a finitely generated ideal `I` is contained in the radical of
`(a)` and in the Jacobson radical, then sufficiently high `I`-adic perturbations of `a` are
associated to `a`. Generalizes `exists_unit_of_sub_mem` from GromovWitten,
`GromovWitten/Algebra/SemilocalMoving.lean` (Apache 2.0), the local input to approximation of
rational sections needed for first Chern class descent. -/
theorem Ideal.exists_pow_associated_of_le_radical_span_singleton {R : Type*} [CommRing R]
    (I : Ideal R) (hfg : I.FG) (hI : I ≤ Ring.jacobson R) (a : R)
    (ha : I ≤ (Ideal.span {a}).radical) :
    ∃ n : ℕ, ∀ c : R, c - a ∈ I ^ n → Associated a c := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha hfg
  refine ⟨n + 1, fun c hc ↦ ?_⟩
  have hpow : I ^ (n + 1) ≤ Ideal.span {a} * I := by
    rw [pow_succ]
    exact Ideal.mul_mono_left hn
  obtain ⟨z, hz, hza⟩ := Ideal.mem_span_singleton_mul.mp (hpow hc)
  exact TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson (hI hz) (dvd_of_eq hza)
