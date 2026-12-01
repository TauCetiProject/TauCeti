/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Coprime.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.Regular.Pair

/-!
# Regularity and `ℤ`-torsion-freeness on principal-adic completions

If multiplication by `r` is injective on a module, it remains injective on its `(r)`-adic
completion (`IsSMulRegular.adicCompletion`), and also on its `(0)`-adic completion
(`IsSMulRegular.adicCompletion_zero`). This needs neither Noetherianity nor finite generation.
In particular the parameter remains a non-zero-divisor when forming a localization of its own adic
completion (`IsRegular.adicCompletion`).

An element that is regular modulo every power of an ideal `I` is regular on the `I`-adic
completion (`AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient`). For a weakly regular
pair `(a, b)` on `M`, the element `a` is regular on `M ⧸ bⁿ M` for every `n`, so it is regular on
the `(b)`-adic completion of `M`, even when `b` itself is not regular on `M`. Likewise, any element
`a` coprime to `b` is regular on the `(b)`-adic completion of any module `M`
(`AdicCompletion.isSMulRegular_of_isCoprime`). Combining regularity at prime divisors of `n` with
coprime primes shows that the `(n)`-adic completion of a `ℤ`-torsion-free commutative ring is
`ℤ`-torsion-free (`AdicCompletion.isSMulRegular_natCast_span_natCast`,
`AdicCompletion.isTorsionFree_int_span_natCast`).
-/

public section

open AdicCompletion RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {r : R}

/-- A regular element on a module is regular on its own principal-adic completion, without
Noetherian or finiteness hypotheses. -/
theorem IsSMulRegular.adicCompletion (hr : IsSMulRegular M r) :
    IsSMulRegular (AdicCompletion (Ideal.span {r}) M) r := by
  apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap R _ r)).mpr
  intro x hx
  apply AdicCompletion.ext
  intro n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (eval (Ideal.span {r}) M (n + 1) x)
  have hzero : Submodule.Quotient.mk (r • a) =
      (0 : M ⧸ ((Ideal.span {r}) ^ (n + 1) • ⊤ : Submodule R M)) := by
    rw [Submodule.Quotient.mk_smul, ha, ← map_smul]
    simpa using congrArg (eval (Ideal.span {r}) M (n + 1)) hx
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp hzero
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hab : a = r ^ n • b := hr (by simpa [pow_succ', mul_smul] using hb.symm)
  have han : Submodule.Quotient.mk a =
      (0 : M ⧸ ((Ideal.span {r}) ^ n • ⊤ : Submodule R M)) := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact ⟨b, trivial, hab.symm⟩
  rw [← transitionMap_comp_eval_apply (Ideal.span {r}) M (Nat.le_succ n) x,
    ← eval_apply, ← ha]
  exact han

/-- A regular element remains regular in its own principal-adic completion as a ring. -/
theorem IsRegular.adicCompletion (hr : IsRegular r) :
    IsRegular (algebraMap R (AdicCompletion (Ideal.span {r}) R) r) :=
  (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr
    ((isSMulRegular_algebraMap_iff (AdicCompletion (Ideal.span {r}) R)).mpr
      hr.left.isSMulRegular.adicCompletion)

/-- An element that is regular on `M ⧸ Iⁿ M` for every `n` is regular on the `I`-adic completion
of `M`. -/
theorem AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient {I : Ideal R}
    (h : ∀ n : ℕ, IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule R M)) r) :
    IsSMulRegular (AdicCompletion I M) r :=
  fun x y hxy ↦ AdicCompletion.ext fun n ↦ h n <| by
    simpa only [val_smul_apply] using congrArg (fun z ↦ z.val n) hxy

/-- For a weakly regular pair `(a, b)` on `M`, the element `a` is regular on the `(b)`-adic
completion of `M`. The element `b` need not be regular on `M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion {a b : R}
    (h : IsWeaklyRegular M [a, b]) : IsSMulRegular (AdicCompletion (Ideal.span {b}) M) a :=
  AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient
    h.isSMulRegular_quotient_pow_smul_top

/-- If `a` and `b` are coprime in `R`, then `a` is regular on the `(b)`-adic completion of any
`R`-module `M`. -/
theorem AdicCompletion.isSMulRegular_of_isCoprime {a b : R} (h : IsCoprime a b) :
    IsSMulRegular (AdicCompletion (Ideal.span {b}) M) a := by
  refine AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient fun j ↦ ?_
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  obtain ⟨u, v, huv⟩ := h.pow_right (n := j)
  intro x hx
  have hb : b ^ j • (v • x) ∈ ((Ideal.span {b}) ^ j • ⊤ : Submodule R M) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact ⟨v • x, trivial, rfl⟩
  have heq : x = u • (a • x) + b ^ j • (v • x) := by
    calc x = (u * a + v * b ^ j) • x := by rw [huv, one_smul]
      _ = u • (a • x) + b ^ j • (v • x) := by rw [add_smul, mul_smul, mul_comm v, mul_smul]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) hb

/-- A regular element on a module remains regular on its `(0)`-adic completion. -/
theorem IsSMulRegular.adicCompletion_zero (hr : IsSMulRegular M r) :
    IsSMulRegular (AdicCompletion (Ideal.span {(0 : R)}) M) r := by
  refine AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient fun j ↦ ?_
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  rcases eq_or_ne j 0 with rfl | hj
  · intro _ _
    simp
  · have hbot : ((Ideal.span {(0 : R)}) ^ j • ⊤ : Submodule R M) = ⊥ := by
      simp [Ideal.bot_pow hj]
    rw [hbot]
    intro x hx
    exact hr (by simpa using hx)

/-- Every nonzero natural number is regular on the `(n)`-adic completion of a `ℤ`-torsion-free
commutative ring. -/
theorem AdicCompletion.isSMulRegular_natCast_span_natCast [Module.IsTorsionFree ℤ R] (n : ℕ)
    {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular (AdicCompletion (Ideal.span {(n : R)}) R) (k : R) := by
  have hRreg : ∀ m : ℕ, m ≠ 0 → IsSMulRegular R (m : R) := fun m hm a b hab ↦ by
    have h0 : (m : ℤ) • (a - b) = 0 := by
      simpa [smul_sub, zsmul_eq_mul, sub_eq_zero] using hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr hm))
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero]
    exact (hRreg k hk).adicCompletion_zero
  · have hreg_n : IsSMulRegular (AdicCompletion (Ideal.span {(n : R)}) R) (n : R) :=
      (hRreg n hn).adicCompletion
    have hreg_prime : ∀ p : ℕ, p.Prime →
        IsSMulRegular (AdicCompletion (Ideal.span {(n : R)}) R) (p : R) := fun p hp ↦ by
      by_cases hpn : p ∣ n
      · obtain ⟨q, rfl⟩ := hpn
        have hmul : IsSMulRegular (AdicCompletion (Ideal.span {((p * q : ℕ) : R)}) R)
            ((q : R) * (p : R)) := by
          rw [mul_comm (q : R) (p : R), ← Nat.cast_mul]
          exact hreg_n
        exact hmul.of_mul
      · exact AdicCompletion.isSMulRegular_of_isCoprime
          (by simpa using (hp.coprime_iff_not_dvd.mpr hpn).isCoprime.map (Int.castRingHom R))
    exact (TauCeti.isSMulRegular_natCast_iff_forall_mem_primeFactors hk).mpr fun p hp ↦
      hreg_prime p (Nat.prime_of_mem_primeFactors hp)

/-- If `R` is `ℤ`-torsion-free, then its `(n)`-adic completion `AdicCompletion (Ideal.span {n}) R`
is `ℤ`-torsion-free for every `n : ℕ`. -/
theorem AdicCompletion.isTorsionFree_int_span_natCast [Module.IsTorsionFree ℤ R] (n : ℕ) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(n : R)}) R) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro z x hzx
  by_contra hx
  push Not at hx
  obtain ⟨hz, hx⟩ := hx
  have hnat : (z.natAbs : R) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul R, ← natCast_zsmul]
    rcases Int.natAbs_eq z with h | h
    · rwa [← h]
    · rw [← neg_eq_zero, ← neg_smul, ← h]
      exact hzx
  exact hx (AdicCompletion.isSMulRegular_natCast_span_natCast n (Int.natAbs_ne_zero.mpr hz)
    (by simpa using hnat))
