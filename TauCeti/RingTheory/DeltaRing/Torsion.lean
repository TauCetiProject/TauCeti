/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.AddPDerivation.Torsion
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# `p`-torsion in `δ`-rings

Let `A` be a `δ`-ring for a prime `p`. If `p x = 0` then `φ(x) = 0` for the Frobenius lift `φ`
(`TauCeti.DeltaRing.frobenius_eq_zero_of_natCast_mul_eq_zero`): applying `δ` to `p x = 0` gives
`δ(p) φ(x) = -p ^ (p - 1) (φ(x) - x ^ p)`, and both `p ^ (p - 1) φ(x)` and `p ^ (p - 1) x ^ p`
vanish since `p ^ (p - 1) x = 0`; as `δ(p) = 1 - p ^ (p - 1)`, this gives `φ(x) = 0`. No
hypothesis that `p` is invertible modulo anything is needed. Consequently `A` is `p`-torsion-free
(`p` is a nonzerodivisor) if `φ` is injective, in particular if `A` is a perfect `δ`-ring, and also
if `A` is reduced, since then `x ^ (p + 1) = x (φ(x) - p δ(x)) = 0` (Bhatt and Scholze, Lemma 2.28;
this uses only the sum rule, `TauCeti.AddPDerivation.natCast_pow_mul_pow_succ_eq_zero`).
Neither hypothesis implies the other (Bhatt and Scholze, Remark 2.29).

If `A ⧸ (p)` is reduced, the identity `φ(x) = 0` for `p`-torsion elements `x` shows that `p` divides
every element killed by a power of `p`
(`TauCeti.DeltaRing.natCast_dvd_of_natCast_pow_mul_eq_zero`). So `A` is also `p`-torsion-free if it
is `p`-adically separated and `A ⧸ (p)` is reduced.

The reduction `A ⧸ (p)` of a perfect `δ`-ring `A` is reduced
(`TauCeti.DeltaRing.IsPerfect.isReduced_quotient`).

## Main results

* `TauCeti.DeltaRing.frobenius_eq_zero_of_natCast_mul_eq_zero`: `p x = 0` implies `φ(x) = 0`.
* `TauCeti.DeltaRing.isRegular_natCast_of_injective_frobenius`,
  `TauCeti.DeltaRing.IsPerfect.isRegular_natCast`: `p` is a nonzerodivisor if `φ` is injective,
  in particular if `A` is perfect.
* `TauCeti.DeltaRing.isRegular_natCast_of_isReduced`: `p` is a nonzerodivisor if `A` is reduced.
* `TauCeti.DeltaRing.natCast_dvd_of_natCast_pow_mul_eq_zero`: if `A ⧸ (p)` is reduced, then `p`
  divides every element killed by a power of `p`.
* `TauCeti.DeltaRing.isRegular_natCast_of_isReduced_quotient`: `p` is a nonzerodivisor if `A` is
  `p`-adically separated and `A ⧸ (p)` is reduced.
* `TauCeti.DeltaRing.IsPerfect.isReduced_quotient`: if `A` is perfect, then `A ⧸ (p)` is reduced.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.28 and Remark 2.29.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- **`p`-torsion is killed by the Frobenius lift** (Bhatt and Scholze, proof of Lemma 2.28): in
a `δ`-ring, `p x = 0` implies `φ(x) = 0`. -/
theorem frobenius_eq_zero_of_natCast_mul_eq_zero {x : A} (hx : (p : A) * x = 0) :
    frobenius p A x = 0 := by
  have h0 : delta p ((p : A) * x) = 0 := by rw [hx, delta_zero]
  rw [delta_mul, delta_natCast_self] at h0
  rw [frobenius_apply]
  -- `linear_combination` cannot handle the truncated exponent `p - 1`, so write `p = k + 1 + 1`
  -- (using `2 ≤ p`, so that `p ^ (p - 1) = p ^ k * p` exposes a factor `p` to cancel with `hx`).
  -- The cast `(p : A)` is generalized first, so that substituting `p` leaves it as one atom.
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  generalize (p : A) = P at h0 hx ⊢
  subst hk
  rw [Nat.add_sub_cancel] at h0
  linear_combination h0 + (P ^ k * x ^ (k + 1)) * hx

/-- **A `δ`-ring with injective Frobenius lift is `p`-torsion-free** (Bhatt and Scholze,
Lemma 2.28). -/
theorem isRegular_natCast_of_injective_frobenius (h : Function.Injective (frobenius p A)) :
    IsRegular (p : A) :=
  isLeftRegular_iff_isRegular.mp <| isLeftRegular_iff_right_eq_zero_of_mul.mpr fun _ hx ↦
    h ((frobenius_eq_zero_of_natCast_mul_eq_zero hx).trans (map_zero _).symm)

/-- **A perfect `δ`-ring is `p`-torsion-free.** -/
theorem IsPerfect.isRegular_natCast (h : IsPerfect p A) : IsRegular (p : A) :=
  isRegular_natCast_of_injective_frobenius h.bijective.injective

/-- **A reduced `δ`-ring is `p`-torsion-free** (Bhatt and Scholze, Lemma 2.28). -/
theorem isRegular_natCast_of_isReduced [IsReduced A] : IsRegular (p : A) :=
  isLeftRegular_iff_isRegular.mp <| isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx ↦
    IsReduced.eq_zero x ⟨p + 1, by
      simpa using (toAddPDerivation p A).natCast_pow_mul_pow_succ_eq_zero (x := x) (d := 0)
        (by simpa using hx)⟩

section IsReducedQuotient

variable [IsReduced (A ⧸ Ideal.span {(p : A)})]

/-- If `A ⧸ (p)` is reduced, then `p` divides every element of `A` killed by a power of `p`. -/
theorem natCast_dvd_of_natCast_pow_mul_eq_zero {x : A} {n : ℕ} (hx : (p : A) ^ n * x = 0) :
    (p : A) ∣ x := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hx
    have h := frobenius_eq_zero_of_natCast_mul_eq_zero hx
    rw [map_mul, map_pow, map_natCast] at h
    have hrad : (Ideal.span {(p : A)}).IsRadical :=
      (Ideal.isRadical_iff_quotient_reduced _).2 inferInstance
    exact Ideal.mem_span_singleton.1 <|
      (frobenius_mem_iff_of_natCast_mem hrad (Ideal.mem_span_singleton_self _)).1 <|
        Ideal.mem_span_singleton.2 (ih h)

/-- **A `p`-adically separated `δ`-ring with reduced reduction modulo `p` is `p`-torsion-free.** -/
theorem isRegular_natCast_of_isReduced_quotient [IsHausdorff (Ideal.span {(p : A)}) A] :
    IsRegular (p : A) := by
  refine isLeftRegular_iff_isRegular.mp <| isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx ↦
    IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih
    rw [← mul_assoc, ← pow_succ'] at hx
    exact pow_succ (p : A) n ▸ mul_dvd_mul_left _ (natCast_dvd_of_natCast_pow_mul_eq_zero hx)

end IsReducedQuotient

/-- The reduction `A ⧸ (p)` of a perfect `δ`-ring `A` is reduced: if `φ` is bijective and `p`
divides `x ^ p`, then `p` divides `φ x`, hence `x`. -/
theorem IsPerfect.isReduced_quotient (h : IsPerfect p A) :
    IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  refine (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd] at hx
  obtain ⟨z, hz⟩ := (dvd_sub_left hx).1 (natCast_dvd_frobenius_sub_pow x)
  obtain ⟨w, rfl⟩ := h.bijective.surjective z
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2
    ⟨w, h.bijective.injective (by rw [hz, map_mul, map_natCast])⟩

end TauCeti.DeltaRing
