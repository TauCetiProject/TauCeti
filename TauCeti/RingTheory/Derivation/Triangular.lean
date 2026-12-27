/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow

/-!
# Scalar linearity of the first off-diagonal term in exponential characteristic

The Leibniz correction for a triangular operator acts diagonally. Thus in
exponential characteristic p the sum with one insertion in the p-th iterate
is linear over the scalar ring, even though its summands need not be.
-/

public section

namespace Derivation

/-- Two additive operators satisfying Leibniz for the same derivation can be
joined by any linear map. The antidiagonal sum with a single insertion of
that map commutes with scalars in exponential characteristic n + 1. -/
theorem sum_antidiagonal_smul_of_leibniz {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (D : Derivation ℤ A A) (X : Module.End ℤ M) (Y : Module.End ℤ N)
    (hX : ∀ a x, X (a • x) = a • X x + D a • x)
    (hY : ∀ a y, Y (a • y) = a • Y y + D a • y)
    (H : M →ₗ[A] N) (n : ℕ) [ExpChar A (n + 1)] (a : A) (x : M) :
    (∑ i ∈ Finset.antidiagonal n, (Y ^ i.1) (H ((X ^ i.2) (a • x)))) =
      a • ∑ i ∈ Finset.antidiagonal n, (Y ^ i.1) (H ((X ^ i.2) x)) := by
  let T : Module.End ℤ (M × N) :=
    (X ∘ₗ LinearMap.fst ℤ M N).prod ((H.restrictScalars ℤ).coprod Y)
  have ht (z : M × N) : T z = (X z.1, H z.1 + Y z.2) := by
    simp only [T, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.coprod_apply, LinearMap.coe_restrictScalars]
  have hl (b : A) (z : M × N) : T (b • z) = b • T z + D b • z := by
    rw [ht, ht, Prod.smul_fst, Prod.smul_snd, hX, hY, _root_.map_smul]
    cases z
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, add_assoc]
  have hp (m : ℕ) (u : M) : (T ^ (m + 1)) (u, 0) =
      ((X ^ (m + 1)) u, ∑ i ∈ Finset.antidiagonal m, (Y ^ i.1) (H ((X ^ i.2) u))) := by
    induction m with
    | zero => simp [ht]
    | succ m ih =>
      rw [pow_succ' T, mul_apply_eq_comp, ih, ht, Finset.Nat.sum_antidiagonal_succ]
      simp only [pow_zero, one_apply_eq_self, pow_succ', mul_apply_eq_comp, map_sum]
  have h := D.pow_expChar_apply_smul_of_leibniz (n + 1) hl a (x, 0)
  rw [Prod.smul_mk, smul_zero, hp, hp] at h
  simpa only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] using congrArg Prod.snd h

end Derivation
