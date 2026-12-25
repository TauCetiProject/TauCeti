/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Katz's Taylor projector

For an operator `N` satisfying `N (x • m) = x • N m + m`, the
truncated Taylor operator `P = ∑ k < p, (-x)^k / k! • N^k` projects onto the kernel of `N`
when `N^p = 0` and `(p - 1)!` is a unit. The Taylor reconstruction formula expresses every
section as a sum of scalar multiples of sections in that kernel. Operators commuting with
`N` and multiplication by `x` also commute with `P`.

These identities apply to covariant derivatives in the local proof of Cartier descent.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (5.1.2)–(5.1.6).
-/

public section

open Finset
open scoped Nat

namespace Module.End

variable {R A M : Type*} [Semiring R] [Ring A]
  [AddCommGroup M] [Module A M] [Module R M] [SMulCommClass R A M]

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

omit [SMulCommClass R A M] in
/-- An endomorphism commutes with the scalar action of a total inverse of a natural number. -/
private theorem map_ringInverse_natCast_smul (L : Module.End R M) (n : ℕ) (m : M) :
    L (Ring.inverse (n : A) • m) = Ring.inverse (n : A) • L m := by
  by_cases hn : IsUnit (n : A)
  · apply hn.smul_left_cancel.mp
    have hmap (y : M) : (n : A) • L y = L ((n : A) • y) := by
      simpa only [Nat.cast_smul_eq_nsmul] using (map_nsmul L n y).symm
    rw [hmap]
    simp only [← mul_smul, Ring.mul_inverse_cancel _ hn, one_smul]
  · simp [hn]

/-- Applying `N` to the `n + 1` term Taylor sum leaves the boundary term
`((-1) ^ n * (Ring.inverse (n ! : A) * x ^ n)) • (N ^ (n + 1)) m`. -/
theorem apply_katzProjector_succ (N : Module.End R M) {x : A}
    (hN : ∀ m, N (x • m) = x • N m + m)
    (m : M) {n : ℕ} (hn : IsUnit (n ! : A)) :
    N (N.katzProjector x (n + 1) m) =
      ((-1 : A) ^ n * (Ring.inverse (n ! : A) * x ^ n)) • (N ^ (n + 1)) m := by
  have hpow (k : ℕ) (y : M) :
      N (x ^ (k + 1) • y) = x ^ (k + 1) • N y + ((k + 1 : ℕ) : A) • (x ^ k • y) := by
    induction k with
    | zero => simpa using hN y
    | succ k ih =>
      have hcomm : Commute (((k + 1 : ℕ) : A)) x := Nat.cast_commute _ _
      rw [pow_succ' x (k + 1), mul_smul, hN, ih, smul_add, ← mul_smul x _ (N y)]
      rw [← mul_smul x _ (x ^ k • y), hcomm.eq.symm,
        mul_smul (((k + 1 : ℕ) : A)) x (x ^ k • y), ← mul_smul x (x ^ k) y,
        ← pow_succ' x k]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  rw [katzProjector_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : IsUnit (n ! : A) := hn.natCast_factorial_of_le n.le_succ
    have hfac : ((n + 1)! : A) = ((n + 1 : ℕ) : A) * n ! := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hu : IsUnit (((n + 1 : ℕ) : A)) :=
      ((Nat.cast_commute _ _).isUnit_mul_iff.mp (hfac ▸ hn)).1
    have hcancel : Ring.inverse ((n + 1)! : A) * ((n + 1 : ℕ) : A) =
        Ring.inverse (n ! : A) := by
      rw [hfac, Ring.inverse_mul (.inl hu), mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
    rw [sum_range_succ, map_add, ih hn']
    have hsign (k : ℕ) : (-1 : A) ^ k = (((-1 : ℤ) ^ k : ℤ) : A) := by simp
    simp only [mul_smul, hsign, Int.cast_smul_eq_zsmul,
      map_zsmul, map_ringInverse_natCast_smul, hpow, smul_add]
    rw [← mul_smul (Ring.inverse ((n + 1)! : A)) (((n + 1 : ℕ) : A)), hcancel,
      ← mul_apply_eq_comp, ← pow_succ']
    simp only [pow_succ (-1 : ℤ), mul_neg_one, neg_zsmul]
    abel

/-- The Taylor projector sends a section killed by `N ^ p` to a horizontal section. -/
theorem apply_katzProjector_eq_zero (N : Module.End R M) {x : A}
    (hN : ∀ m, N (x • m) = x • N m + m)
    {p : ℕ} (hfac : IsUnit ((p - 1)! : A)) (m : M) (hpow : (N ^ p) m = 0) :
    N (N.katzProjector x p m) = 0 := by
  obtain rfl | hp := p.eq_zero_or_pos
  · simp [katzProjector_apply]
  have h := N.apply_katzProjector_succ hN m hfac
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
  -- Terms of total degree at least `p` vanish by nilpotence.
  let F (j k : ℕ) : M :=
    ((-1 : A) ^ k * (Ring.inverse (j ! : A) * Ring.inverse (k ! : A))) •
      (x ^ (j + k) • (N ^ (j + k)) m)
  have hF : ∀ j ∈ range p,
      (Ring.inverse (j ! : A) * x ^ j) • N.katzProjector x p ((N ^ j) m) =
        ∑ k ∈ range (p - j), F j k := by
    intro j hj
    have hjzero : (N ^ (p - j)) ((N ^ j) m) = 0 := by
      rw [← Module.End.pow_add_apply, Nat.sub_add_cancel (mem_range.mp hj).le, hN]
    rw [katzProjector_apply, N.sum_range_smul_pow_apply_eq_of_le _ hjzero (Nat.sub_le p j),
      smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hsign (a : A) : Commute a ((-1 : A) ^ k) := (Commute.neg_one_right a).pow_right k
    have hinv : Commute (x ^ j) (Ring.inverse (k ! : A)) :=
      (Nat.cast_commute _ _).symm.ringInverse_right
    simp only [F, hpow, pow_add x, smul_smul, mul_assoc]
    rw [(hsign (x ^ j)).left_comm, (hsign (Ring.inverse (j ! : A))).left_comm, hinv.left_comm]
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
  have hm₁ : (N ^ (1 : ℕ)) m = 0 := by simpa only [pow_one] using hm
  rw [katzProjector_apply, N.sum_range_smul_pow_apply_eq_of_le _ hm₁ hp]
  simp

/-- The Taylor projector is a projection onto the kernel of the nilpotent covariant derivative. -/
theorem isProj_katzProjector (N : Module.End R M) {x : A}
    (hN : ∀ m, N (x • m) = x • N m + m)
    {p : ℕ} (hfac : IsUnit ((p - 1)! : A)) (hpow : N ^ p = 0) :
    LinearMap.IsProj (LinearMap.ker N) (N.katzProjector x p) := by
  constructor
  · intro m
    rw [LinearMap.mem_ker]
    exact N.apply_katzProjector_eq_zero hN hfac m (by simp [hpow])
  · intro m hm
    obtain rfl | hp := p.eq_zero_or_pos
    · have hm₀ : m = 0 := by simpa using LinearMap.congr_fun hpow m
      simp [hm₀]
    · exact N.katzProjector_apply_of_apply_eq_zero x hp (LinearMap.mem_ker.mp hm)

/-- An endomorphism commuting with `N` and multiplication by the coordinate `x` commutes
with the Taylor projector. -/
theorem commute_katzProjector (N L : Module.End R M) {x : A}
    (hL : ∀ m, L (x • m) = x • L m)
    (h : Commute L N) (n : ℕ) : Commute L (N.katzProjector x n) := by
  ext m
  simp only [mul_apply_eq_comp, katzProjector_apply, map_sum]
  have hpow (k : ℕ) (y : M) : L (x ^ k • y) = x ^ k • L y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hL, ih, smul_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : A) ^ k = (((-1 : ℤ) ^ k : ℤ) : A) := by simp
  simp only [mul_smul, hsign, Int.cast_smul_eq_zsmul, map_zsmul,
    map_ringInverse_natCast_smul, hpow, (h.pow_right k).apply_apply m]

end Module.End
