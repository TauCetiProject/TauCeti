/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.HilbertSamuel
import TauCeti.RingTheory.Length

/-!
# The Hilbert–Samuel polynomial of a power of an ideal

Let `I` be a finitely generated ideal of a commutative ring `R` and `M` an `R`-module. For `s ≠ 0`
the `I ^ s`-adic filtration of `M` is a subsequence of the `I`-adic one:
`(I ^ s) ^ (n + 1) = I ^ ((s n + (s - 1)) + 1)`. The Hilbert–Samuel polynomial of `I ^ s` is
therefore that of `I` with `s X + (s - 1)` substituted for `X`. It has the same degree, and the
multiplicity in every dimension `d` at least that degree is multiplied by `s ^ d`. If `M / IM` has
infinite length, all these polynomials and multiplicities are zero.

## Main results

* `Ideal.hilbertSamuelPoly_pow`: the Hilbert–Samuel polynomial of `I ^ s`.
* `Ideal.natDegree_hilbertSamuelPoly_pow`: it has the same degree as that of `I`.
* `Ideal.hilbertSamuelMultiplicity_pow`: `e_{I ^ s}^d(M) = s ^ d e_I^d(M)`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press (1986), §14, Formula 14.3.
-/

public section

open Filter Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The Hilbert–Samuel polynomial of `I ^ s`, for `s ≠ 0`, is that of `I` with `s X + (s - 1)`
substituted for `X`, when `I` is finitely generated. Both sides are zero if `M / IM` has infinite
length. -/
theorem hilbertSamuelPoly_pow (hI : I.FG) {s : ℕ} (hs : s ≠ 0) :
    (I ^ s).hilbertSamuelPoly M = (I.hilbertSamuelPoly M).comp (C (s : ℚ) * X + C (s - 1 : ℚ)) := by
  by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  swap
  · have hMs : ¬IsFiniteLength R (M ⧸ (I ^ s • (⊤ : Submodule R M))) := fun h ↦ by
      rw [← Module.length_ne_top_iff] at hM h
      exact hM (ne_top_of_le_ne_top h (TauCeti.length_quotient_anti
        (Submodule.smul_mono_left (pow_le_self hs))))
    rw [hilbertSamuelPoly_eq_zero_of_not_isFiniteLength _ hM,
      hilbertSamuelPoly_eq_zero_of_not_isFiniteLength _ hMs, zero_comp]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs
  have hlin : Tendsto (fun n : ℕ ↦ (t + 1) * n + t) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.le_mul_of_pos_left n t.succ_pos).trans (Nat.le_add_right _ t))
      tendsto_id
  refine (eq_hilbertSamuelPoly_of_eventually_eval_eq _ ?_).symm
  filter_upwards [hlin.eventually (I.eventually_eval_hilbertSamuelPoly hI hM)] with n hn
  rw [← pow_mul, show (t + 1) * (n + 1) = (t + 1) * n + t + 1 by ring, ← hn, eval_comp]
  simp

/-- For `s ≠ 0`, the Hilbert–Samuel polynomials of `I ^ s` and `I` have the same degree, when `I` is
finitely generated. -/
theorem natDegree_hilbertSamuelPoly_pow (hI : I.FG) {s : ℕ} (hs : s ≠ 0) :
    ((I ^ s).hilbertSamuelPoly M).natDegree = (I.hilbertSamuelPoly M).natDegree := by
  rw [hilbertSamuelPoly_pow hI hs, natDegree_comp, natDegree_linear (Nat.cast_ne_zero.mpr hs),
    mul_one]

/-- **The multiplicity of a power of an ideal**: `e_{I ^ s}^d(M) = s ^ d e_I^d(M)` for `s ≠ 0` and
every `d` at least the degree of the Hilbert–Samuel polynomial of `I`, when `I` is finitely
generated. -/
theorem hilbertSamuelMultiplicity_pow (hI : I.FG) {s : ℕ} (hs : s ≠ 0) {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    (I ^ s).hilbertSamuelMultiplicity M d = s ^ d * I.hilbertSamuelMultiplicity M d := by
  have hdeg := natDegree_hilbertSamuelPoly_pow (M := M) hI hs
  obtain hlt | rfl := hd.lt_or_eq
  · rw [hilbertSamuelMultiplicity_eq_zero_of_natDegree_lt _ hlt,
      hilbertSamuelMultiplicity_eq_zero_of_natDegree_lt _ (hdeg.trans_lt hlt), mul_zero]
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have hq : (C (s : ℚ) * X + C (s - 1 : ℚ)).natDegree ≠ 0 := by
    rw [natDegree_linear hs']
    exact one_ne_zero
  have hc := leadingCoeff_comp (p := I.hilbertSamuelPoly M) hq
  rw [← hilbertSamuelPoly_pow hI hs, leadingCoeff_linear hs', ← coeff_natDegree,
    ← coeff_natDegree, hdeg] at hc
  rw [← Nat.cast_inj (R := ℚ), natCast_hilbertSamuelMultiplicity _ hdeg.le, hc, Nat.cast_mul,
    natCast_hilbertSamuelMultiplicity _ le_rfl, Nat.cast_pow]
  ring

end Ideal
