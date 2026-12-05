/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# `p`-torsion in `δ`-rings

Let `A` be a `δ`-ring for a prime `p`. If `p x = 0` then `φ(x) = 0` for the Frobenius lift `φ`
(`TauCeti.DeltaRing.frobenius_eq_zero_of_natCast_mul_eq_zero`): applying `δ` to `p x = 0` gives
`δ(p) φ(x) = -p ^ (p - 1) (φ(x) - x ^ p)`, and both `p ^ (p - 1) φ(x)` and `p ^ (p - 1) x ^ p`
vanish since `p ^ (p - 1) x = 0`; as `δ(p) = 1 - p ^ (p - 1)`, this gives `φ(x) = 0`. No
hypothesis that `p` is invertible modulo anything is needed. Consequently `A` is `p`-torsion-free
(`p` is a nonzerodivisor) if `φ` is injective, in particular if `A` is a perfect `δ`-ring, and also
if `A` is reduced, since then `x ^ (p + 1) = x (φ(x) - p δ(x)) = 0` (Bhatt and Scholze, Lemma 2.28).
Neither hypothesis implies the other (Bhatt and Scholze, Remark 2.29).

## Main results

* `TauCeti.DeltaRing.frobenius_eq_zero_of_natCast_mul_eq_zero`: `p x = 0` implies `φ(x) = 0`.
* `TauCeti.DeltaRing.isRegular_natCast_of_injective_frobenius`,
  `TauCeti.DeltaRing.IsPerfect.isRegular_natCast`: `p` is a nonzerodivisor if `φ` is injective,
  in particular if `A` is perfect.
* `TauCeti.DeltaRing.isRegular_natCast_of_isReduced`: `p` is a nonzerodivisor if `A` is reduced.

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

/-- In a `δ`-ring, `p x = 0` implies `x ^ (p + 1) = 0`: `x ^ p = φ(x) - p δ(x)`. -/
private theorem pow_succ_eq_zero_of_natCast_mul_eq_zero {x : A} (hx : (p : A) * x = 0) :
    x ^ (p + 1) = 0 := by
  have h := frobenius_eq_zero_of_natCast_mul_eq_zero hx
  rw [frobenius_apply] at h
  linear_combination x * h - delta p x * hx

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
    IsReduced.eq_zero x ⟨_, pow_succ_eq_zero_of_natCast_mul_eq_zero hx⟩

end TauCeti.DeltaRing
