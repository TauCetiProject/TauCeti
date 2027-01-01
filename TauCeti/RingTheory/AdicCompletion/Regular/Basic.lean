/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.Regular.Pair

/-!
# Regularity and `ℤ`-torsion-freeness on principal-adic completions

If multiplication by `r` is injective on a module, it remains injective on its `(r)`-adic
completion (`IsSMulRegular.adicCompletion`). This needs neither Noetherianity nor finite
generation. In particular the parameter remains a non-zero-divisor when forming a localization of
its own adic completion (`IsRegular.adicCompletion`).

An element that is regular modulo every power of an ideal `I` is regular on the `I`-adic
completion (`AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient`). For a weakly regular
pair `(a, b)` on `M`, the element `a` is regular on `M ⧸ bⁿ M` for every `n`, so it is regular on
the `(b)`-adic completion of `M`, even when `b` itself is not regular on `M`. Likewise, any element
`a` coprime to `b` is regular on the `(b)`-adic completion of any module `M`
(`AdicCompletion.isSMulRegular_of_isCoprime`). So if `bᴺ a` kills `M`, then `bᴺ` kills this
completion (`AdicCompletion.pow_smul_eq_zero_of_isCoprime`). Combining regularity at prime divisors
of `n` with coprime primes shows that the `(n)`-adic completion of a `ℤ`-torsion-free `R`-module is
`ℤ`-torsion-free (`AdicCompletion.isSMulRegular_natCast_span_natCast`,
`AdicCompletion.isTorsionFree_int_span_natCast`).

## References

* The `ℤ`-torsion-freeness results for `(n)`-adic completions are adapted and generalized from
  https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean` (`New.Variety.Envelope`).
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

/-- Multiplication by `p` is injective on the `p`-adic completion of any subalgebra of
`R[1/p]`. -/
theorem Subalgebra.isSMulRegular_natCast_adicCompletion_localizationAway (p : ℕ)
    (S : Subalgebra R (Localization.Away (p : R))) :
    IsSMulRegular (AdicCompletion (Ideal.span {(p : S)}) S)
      (p : AdicCompletion (Ideal.span {(p : S)}) S) := by
  have h : IsRegular (p : S) :=
    (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr
      (Subalgebra.isSMulRegular_natCast_localizationAway p S)
  simpa only [map_natCast] using h.adicCompletion.left.isSMulRegular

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
  have hb : b ^ j • (v • x) ∈ ((Ideal.span {b}) ^ j • ⊤ : Submodule R M) :=
    Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self b) j) trivial
  have heq : x = u • (a • x) + b ^ j • (v • x) := by
    calc x = (u * a + v * b ^ j) • x := by rw [huv, one_smul]
      _ = u • (a • x) + b ^ j • (v • x) := by rw [add_smul, mul_smul, mul_comm v, mul_smul]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) hb

/-- If `b ^ N * m` kills `M` and `m` is coprime to `b`, then `b ^ N` kills the `(b)`-adic completion
of `M`. -/
theorem AdicCompletion.pow_smul_eq_zero_of_isCoprime {b m : R} {N : ℕ} (h : IsCoprime b m)
    (hM : ∀ x : M, (b ^ N * m) • x = 0) (t : AdicCompletion (Ideal.span {b}) M) :
    b ^ N • t = 0 := by
  -- `m` is regular on the completion, and `b ^ N * m` kills it
  refine (isSMulRegular_of_isCoprime h.symm).right_eq_zero_of_smul ?_
  rw [smul_smul, mul_comm]
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (t.val n)
  rw [val_smul_apply, val_zero_apply, ← hy, ← Submodule.Quotient.mk_smul, hM,
    Submodule.Quotient.mk_zero]

/-- Every nonzero natural number is regular on the `(n)`-adic completion of a `ℤ`-torsion-free
`R`-module `M`. -/
theorem AdicCompletion.isSMulRegular_natCast_span_natCast [Module.IsTorsionFree ℤ M] (n : ℕ)
    {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular (AdicCompletion (Ideal.span {(n : R)}) M) (k : R) := by
  have hMreg : ∀ m : ℕ, m ≠ 0 → IsSMulRegular M (m : R) := fun m hm ↦
    TauCeti.isSMulRegular_natCast_iff.mpr
      ((HasUniqueDiv.of_isTorsionFree ℤ M).nsmul_right_injective hm)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, Ideal.span_singleton_zero]
    exact ((AdicCompletion.ofLinearEquiv ⊥ M).isSMulRegular_congr (k : R)).mp (hMreg k hk)
  · have hreg_n : IsSMulRegular (AdicCompletion (Ideal.span {(n : R)}) M) (n : R) :=
      (hMreg n hn).adicCompletion
    refine (TauCeti.isSMulRegular_natCast_iff_forall_mem_primeFactors hk).mpr fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpn : p ∣ n
    · exact (TauCeti.isSMulRegular_natCast_iff_forall_mem_primeFactors hn).mp hreg_n p
        (Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn⟩)
    · exact AdicCompletion.isSMulRegular_of_isCoprime
        (hp_prime.coprime_iff_not_dvd.mpr hpn).cast

/-- If an `R`-module `M` is `ℤ`-torsion-free, then its `(n)`-adic completion
`AdicCompletion (Ideal.span {n}) M` is `ℤ`-torsion-free for every `n : ℕ`. -/
theorem AdicCompletion.isTorsionFree_int_span_natCast [Module.IsTorsionFree ℤ M] (n : ℕ) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(n : R)}) M) :=
  Module.isTorsionFree_int_iff_hasUniqueDiv.mpr <|
    hasUniqueDiv_iff_isSMulRegular.mpr fun _ hk ↦
      TauCeti.isSMulRegular_natCast_iff.mp (isSMulRegular_natCast_span_natCast (R := R) n hk)
