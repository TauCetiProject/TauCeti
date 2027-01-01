/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.RingTheory.WittVector.Truncated.Basic

import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Frobenius on truncated Witt vectors

The Witt Frobenius takes length `n + 1` to length `n` over any commutative
coefficient ring. Its output coordinate `i` only uses input coordinates through
`i + 1`. This yields a transition map compatible with restriction and with
changing the coefficient ring.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Lemma 3.2 and the discussion preceding it.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- The length-reducing Witt Frobenius `W_(n+1)(R) → W_n(R)`. -/
noncomputable def frobenius (n : ℕ) :
    TruncatedWittVector p (n + 1) R →+* TruncatedWittVector p n R :=
  (WittVector.truncate (n + 1)).liftOfRightInverse out truncateFun_out
    ⟨(WittVector.truncate n).comp WittVector.frobenius, by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      apply TruncatedWittVector.ext
      intro i
      rw [WittVector.coeff_truncate, coeff_zero]
      have h := WittVector.coeff_frobenius_congr (x := x) (y := 0) (i := i.val)
        (fun j hj ↦ by rw [WittVector.zero_coeff, hx j (by have := i.isLt; omega)])
      simpa only [map_zero, WittVector.zero_coeff] using h⟩

/-- Finite Frobenius agrees with full Witt Frobenius on a truncated vector. -/
@[simp]
theorem frobenius_wittVector_truncate (n : ℕ) (x : WittVector p R) :
    frobenius n (WittVector.truncate (n + 1) x) =
      WittVector.truncate n (WittVector.frobenius x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- Applying full Witt Frobenius to the zero-padded input computes the finite Frobenius. -/
theorem frobenius_apply (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    frobenius n x = WittVector.truncate n (WittVector.frobenius x.out) := by
  have hout : WittVector.truncate (n + 1) x.out = x := truncateFun_out x
  simpa only [hout] using frobenius_wittVector_truncate n x.out

/-- Restricting the output of Frobenius agrees with restricting its input. -/
@[simp]
theorem truncate_frobenius {n m : ℕ} (h : n ≤ m) (x : TruncatedWittVector p (m + 1) R) :
    truncate h (frobenius m x) = frobenius n (truncate (Nat.succ_le_succ h) x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
  simp only [frobenius_wittVector_truncate, truncate_wittVector_truncate]

/-- Restriction commutes with the length-reducing Frobenius as ring homomorphisms. -/
theorem truncate_comp_frobenius {n m : ℕ} (h : n ≤ m) :
    (truncate h).comp (frobenius (p := p) (R := R) m) =
      (frobenius n).comp (truncate (Nat.succ_le_succ h)) :=
  RingHom.ext (truncate_frobenius h)

/-- Finite Witt Frobenius commutes with changing the coefficient ring. -/
@[simp]
theorem map_frobenius (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p (n + 1) R) :
    map n f (frobenius n x) = frobenius n (map (n + 1) f x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [frobenius_wittVector_truncate, map_wittVector_truncate, WittVector.map_frobenius]

/-- Frobenius shifts the ghost components by one. -/
@[simp]
theorem ghostComponent_frobenius (n : ℕ) (x : TruncatedWittVector p (n + 1) R) (i : Fin n) :
    ghostComponent i (frobenius n x) = ghostComponent i.succ x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [frobenius_wittVector_truncate, ghostComponent_wittVector_truncate,
    WittVector.ghostComponent_frobenius, Fin.val_succ]

/-- The zeroth coordinate of finite Frobenius is the first ghost coordinate of the input. -/
@[simp]
theorem coeff_frobenius_zero (n : ℕ) (x : TruncatedWittVector p (n + 2) R) :
    (frobenius (n + 1) x).coeff 0 = x.coeff 0 ^ p + (p : R) * x.coeff 1 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 2) R x
  simp only [frobenius_wittVector_truncate, WittVector.coeff_truncate,
    WittVector.coeff_frobenius_zero, Fin.val_zero, Fin.val_one]

/-- Over a ring killed by `p`, the zeroth coordinate intertwines Witt Frobenius
with the `p`th power map. -/
theorem constantCoeff_comp_frobenius (hp : (p : R) = 0) (n : ℕ) :
    constantCoeff.comp (frobenius (p := p) (R := R) (n + 1)) =
      (TauCeti.powRingHom R p hp).comp constantCoeff := by
  ext x
  simp only [RingHom.comp_apply, constantCoeff_apply, coeff_frobenius_zero,
    hp, zero_mul, add_zero, TauCeti.powRingHom_apply]

/-- In characteristic `p`, finite Frobenius raises the retained coordinates to the `p`th power. -/
@[simp]
theorem coeff_frobenius_charP [CharP R p] (n : ℕ) (x : TruncatedWittVector p (n + 1) R)
    (i : Fin n) : (frobenius n x).coeff i = x.coeff i.castSucc ^ p := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [frobenius_wittVector_truncate, WittVector.coeff_truncate,
    WittVector.coeff_frobenius_charP, Fin.val_castSucc]

/-- Each coordinate of a Witt vector fixed by a positive iterate of coefficient
Frobenius is integral over any base ring of the coefficient algebra. -/
theorem isIntegral_coeff_of_map_iterateFrobenius_eq {n a : ℕ} [Algebra R S] [CharP S p]
    (x : TruncatedWittVector p n S) (ha : a ≠ 0)
    (hx : map n (iterateFrobenius S p a) x = x) (i : Fin n) : IsIntegral R (x.coeff i) := by
  have hq : 1 < p ^ a := Nat.one_lt_pow ha (Fact.out : p.Prime).one_lt
  apply TauCeti.isIntegral_of_pow_eq_self hq.ne'
  simpa only [map_coeff, iterateFrobenius_def] using congrArg (·.coeff i) hx

end TruncatedWittVector
