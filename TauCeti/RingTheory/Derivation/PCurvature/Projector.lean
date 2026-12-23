/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.End.Basic

/-!
# Katz's Taylor projector

For an operator `N` satisfying a Leibniz rule along a derivation `D`, with `D x = 1`, the
truncated Taylor operator `P = ∑ k < p, (-x)^k / k! • N^k` projects onto the kernel of `N`
when `N^p = 0` and `(p - 1)!` is a unit. The Taylor reconstruction formula expresses every
section as a sum of scalar multiples of sections in that kernel. Operators commuting with
`N` whose symbols annihilate `x` also commute with `P`.

These identities apply to covariant derivatives in the local proof of Cartier descent.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (5.1.2)–(5.1.6).
-/

public section

open Finset
open scoped Nat

namespace Module.End

variable {R A M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The truncated Taylor operator in the coordinate `x`, with `n` terms. -/
noncomputable def katzProjector (N : Module.End R M) (x : A) (n : ℕ) : Module.End R M :=
  ∑ k ∈ range n, ((-1 : A) ^ k * (Ring.inverse (k ! : A) * x ^ k)) • N ^ k

/-- Katz's truncated Taylor operator as a sum of scalar multiples of powers of `N`. -/
theorem katzProjector_def (N : Module.End R M) (x : A) (n : ℕ) :
    N.katzProjector x n =
      ∑ k ∈ range n, ((-1 : A) ^ k * (Ring.inverse (k ! : A) * x ^ k)) • N ^ k := (rfl)

/-- Evaluation of Katz's truncated Taylor operator. -/
theorem katzProjector_apply (N : Module.End R M) (x : A) (n : ℕ) (m : M) :
    N.katzProjector x n m =
      ∑ k ∈ range n, ((-1 : A) ^ k * (Ring.inverse (k ! : A) * x ^ k)) • (N ^ k) m := by
  simp [katzProjector, LinearMap.sum_apply]

/-- Applying the covariant derivative to a truncated Taylor sum leaves only the last term. -/
theorem apply_katzProjector_succ (N : Module.End R M) (D : Derivation R A A)
    (hN : ∀ a m, N (a • m) = a • N m + D a • m) {x : A} (hx : D x = 1)
    (m : M) {n : ℕ} (hn : IsUnit (n ! : A)) :
    N (N.katzProjector x (n + 1) m) =
      ((-1 : A) ^ n * (Ring.inverse (n ! : A) * x ^ n)) • (N ^ (n + 1)) m := by
  rw [katzProjector_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : IsUnit (n ! : A) := hn.natCast_factorial_of_le n.le_succ
    have hd : D ((-1) ^ (n + 1) * (Ring.inverse ((n + 1)! : A) * x ^ (n + 1))) =
        (-1) ^ (n + 1) * (Ring.inverse (n ! : A) * x ^ n) := by
      rw [D.leibniz, D.leibniz_ringInverse_factorial_mul_pow_succ hx hn]
      simp [D.leibniz_pow]
    rw [sum_range_succ, map_add, ih hn', hN, hd, ← mul_apply_eq_comp, ← pow_succ']
    simp only [pow_succ (-1 : A), mul_neg_one, neg_mul, neg_smul]
    abel

/-- The Taylor projector sends a section killed by `N ^ p` to a horizontal section. -/
theorem apply_katzProjector_eq_zero (N : Module.End R M) (D : Derivation R A A)
    (hN : ∀ a m, N (a • m) = a • N m + D a • m) {x : A} (hx : D x = 1)
    {p : ℕ} (hp : 0 < p) (hfac : IsUnit ((p - 1)! : A)) (m : M) (hpow : (N ^ p) m = 0) :
    N (N.katzProjector x p m) = 0 := by
  have h := N.apply_katzProjector_succ D hN hx m hfac
  rw [Nat.sub_add_cancel hp, hpow, smul_zero] at h
  exact h

/-- **Taylor reconstruction.** If `(N ^ p) m = 0` and `(p - 1)!` is invertible, the section `m`
is recovered from its projected derivatives by summing the divided powers times those sections. -/
theorem sum_katzProjector_eq (N : Module.End R M) (x : A) (m : M) {p : ℕ}
    (hp : IsUnit ((p - 1)! : A)) (hN : (N ^ p) m = 0) :
    ∑ j ∈ range p, (Ring.inverse (j ! : A) * x ^ j) • N.katzProjector x p ((N ^ j) m) = m := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simpa [eq_comm] using hN
  have hpow (k j : ℕ) : (N ^ k) ((N ^ j) m) = (N ^ (j + k)) m := by
    rw [← Module.End.pow_add_apply, add_comm]
  have hzero {n : ℕ} (hn : p ≤ n) : (N ^ n) m = 0 := by
    exact Module.End.pow_map_zero_of_le hn hN
  -- Terms of total degree at least `p` vanish by nilpotence.
  let F (j k : ℕ) : M :=
    ((-1 : A) ^ k * (Ring.inverse (j ! : A) * Ring.inverse (k ! : A))) •
      (x ^ (j + k) • (N ^ (j + k)) m)
  have hF : ∀ j ∈ range p,
      (Ring.inverse (j ! : A) * x ^ j) • N.katzProjector x p ((N ^ j) m) =
        ∑ k ∈ range (p - j), F j k := by
    intro j _
    rw [katzProjector_apply, smul_sum, ← sum_subset (range_subset_range.mpr (Nat.sub_le p j))]
    · refine sum_congr rfl fun k _ ↦ ?_
      simp only [F, hpow, pow_add x, smul_smul]
      congr 1
      ring
    · intro k _ hk
      simp only [mem_range, not_lt] at hk
      rw [hpow, hzero (by omega), smul_zero, smul_zero]
  rw [sum_congr rfl hF, ← sum_range_diag_flip]
  -- Grouping the terms by total degree leaves only the constant term.
  have hdiag : ∀ n ∈ range p, ∑ i ∈ range (n + 1), F i (n - i) =
      if n = 0 then m else 0 := by
    intro n hn
    have hcoef := TauCeti.sum_range_neg_one_pow_mul_ringInverse_factorial
      (hp.natCast_factorial_of_lt (mem_range.mp hn))
    calc
      ∑ i ∈ range (n + 1), F i (n - i) =
          (∑ i ∈ range (n + 1), (-1 : A) ^ (n - i) *
            (Ring.inverse (i ! : A) * Ring.inverse ((n - i)! : A))) • (x ^ n • (N ^ n) m) := by
        rw [sum_smul]
        refine sum_congr rfl fun i hi ↦ ?_
        simp only [F, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
      _ = if n = 0 then m else 0 := by
        rw [hcoef]
        split_ifs with h <;> simp [h]
  rw [sum_congr rfl hdiag, sum_ite_eq']
  simp [hp0]

/-- A horizontal section is fixed by the Taylor projector with a positive number of terms. -/
theorem katzProjector_apply_of_apply_eq_zero (N : Module.End R M) (x : A) {p : ℕ}
    (hp : 0 < p) {m : M} (hm : N m = 0) : N.katzProjector x p m = m := by
  rw [katzProjector_apply, sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp
  · intro j _ hj
    rw [Module.End.pow_map_zero_of_le (Nat.one_le_iff_ne_zero.mpr hj) hm, smul_zero]

/-- The Taylor projector is a projection onto the kernel of the nilpotent covariant derivative. -/
theorem isProj_katzProjector (N : Module.End R M) (D : Derivation R A A)
    (hN : ∀ a m, N (a • m) = a • N m + D a • m) {x : A} (hx : D x = 1)
    {p : ℕ} (hp : 0 < p) (hfac : IsUnit ((p - 1)! : A)) (hpow : N ^ p = 0) :
    LinearMap.IsProj (LinearMap.ker N) (N.katzProjector x p) := by
  constructor
  · intro m
    rw [LinearMap.mem_ker]
    exact N.apply_katzProjector_eq_zero D hN hx hp hfac m (by simp [hpow])
  · intro m hm
    exact N.katzProjector_apply_of_apply_eq_zero x hp (LinearMap.mem_ker.mp hm)

/-- The Taylor projector has range equal to the kernel of the nilpotent covariant derivative. -/
theorem range_katzProjector_eq_ker (N : Module.End R M) (D : Derivation R A A)
    (hN : ∀ a m, N (a • m) = a • N m + D a • m) {x : A} (hx : D x = 1)
    {p : ℕ} (hp : 0 < p) (hfac : IsUnit ((p - 1)! : A)) (hpow : N ^ p = 0) :
    LinearMap.range (N.katzProjector x p) = LinearMap.ker N :=
  (N.isProj_katzProjector D hN hx hp hfac hpow).range

/-- A covariant derivative commuting with `N` and whose symbol annihilates the coordinate `x`
commutes with the Taylor projector. -/
theorem commute_katzProjector (N L : Module.End R M) (D : Derivation R A A)
    (hL : ∀ a m, L (a • m) = a • L m + D a • m) {x : A} (hx : D x = 0)
    (h : Commute L N) (n : ℕ) : Commute L (N.katzProjector x n) := by
  ext m
  simp only [mul_apply_eq_comp, katzProjector_apply, map_sum, hL]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcoeff : D ((-1) ^ k * (Ring.inverse (k ! : A) * x ^ k)) = 0 := by
    simp [D.leibniz, D.leibniz_pow, hx, D.leibniz_ringInverse]
  rw [(h.pow_right k).apply_apply m, hcoeff, zero_smul, add_zero]

end Module.End
