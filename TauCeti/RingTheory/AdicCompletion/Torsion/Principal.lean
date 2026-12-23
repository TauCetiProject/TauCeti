/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Elements of a principal-adic completion killed by a power of the parameter

Let `r` be an element of a commutative ring `R`, let `M` be an `R`-module and let `x` be an element
of the `(r)`-adic completion of `M`. If a power of `r` kills `x`, then each level of `x` is the
class of an element of `M` that the same power of `r` kills. So one level of `x` can show that no
power of `r` kills `x`, and that `x` stays nonzero after `r` is inverted. For `R = ℤ` and a prime
`r = p` this says: if the first level of `x` in `M / p M` is not the class of a `p`-power torsion
element of `M`, then no power of `p` kills `x`, and its image in any localization of the completion
at the powers of `p` is nonzero.

## Main results

* `AdicCompletion.exists_pow_smul_eq_zero_and_mkQ_eq_eval`: if `r ^ k • x = 0`, then every level
  of `x` is the class of an element of `M` that `r ^ k` kills.
* `AdicCompletion.pow_smul_ne_zero_of_forall_mkQ_ne_eval`: if one level of `x` is not the class of
  an element of `M` killed by a power of `r`, then no power of `r` kills `x`.
* `AdicCompletion.apply_ne_zero_of_isLocalizedModule_of_forall_mkQ_ne_eval`: under the same
  hypothesis, `x` has nonzero image in every localization of the completion at the powers of `r`.
-/

public section

open Pointwise

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

/-- If `r ^ k` kills an element `x` of the `(r)`-adic completion of `M`, then for every `n` the
level `n` of `x` is the class of an element of `M` that `r ^ k` kills. -/
theorem exists_pow_smul_eq_zero_and_mkQ_eq_eval (x : AdicCompletion (Ideal.span {r}) M) {k : ℕ}
    (hx : r ^ k • x = 0) (n : ℕ) :
    ∃ t : M, r ^ k • t = 0 ∧
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t = eval (Ideal.span {r}) M n x := by
  have hpow (m : ℕ) : (Ideal.span {r} ^ m • ⊤ : Submodule R M) = r ^ m • ⊤ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (eval (Ideal.span {r}) M (n + k) x)
  have hka : Submodule.mkQ (Ideal.span {r} ^ (n + k) • ⊤ : Submodule R M) (r ^ k • a) = 0 := by
    rw [map_smul, ha, ← map_smul, hx, map_zero]
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hpow, Submodule.mem_smul_pointwise_iff_exists] at hka
  obtain ⟨y, -, hy⟩ := hka
  refine ⟨a - r ^ n • y, ?_, ?_⟩
  · rw [smul_sub, smul_smul, ← pow_add, Nat.add_comm k n, hy]
    exact sub_self _
  · have hry : Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) (r ^ n • y) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hpow]
      exact Submodule.smul_mem_pointwise_smul y _ ⊤ Submodule.mem_top
    simp only [map_sub, hry, sub_zero, eval_apply]
    rw [← transitionMap_comp_eval_apply _ _ (Nat.le_add_right n k) x, ← eval_apply, ← ha]
    simp

/-- Let `x` be an element of the `(r)`-adic completion of `M`, and suppose that its level `n` is
not the class of any element of `M` that a power of `r` kills. Then `r ^ k • x ≠ 0` for every
`k`. -/
theorem pow_smul_ne_zero_of_forall_mkQ_ne_eval (x : AdicCompletion (Ideal.span {r}) M) (n : ℕ)
    (hx : ∀ (k : ℕ) (t : M), r ^ k • t = 0 →
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t ≠ eval (Ideal.span {r}) M n x)
    (k : ℕ) : r ^ k • x ≠ 0 := fun hk ↦ by
  obtain ⟨t, ht, htx⟩ := exists_pow_smul_eq_zero_and_mkQ_eq_eval x hk n
  exact hx k t ht htx

/-- Let `x` be an element of the `(r)`-adic completion of `M`, and suppose that its level `n` is
not the class of any element of `M` that a power of `r` kills. Then `x` has nonzero image under
every localization map `f` of the completion at the powers of `r`. -/
theorem apply_ne_zero_of_isLocalizedModule_of_forall_mkQ_ne_eval
    {N : Type*} [AddCommMonoid N] [Module R N]
    (f : AdicCompletion (Ideal.span {r}) M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers r) f]
    (x : AdicCompletion (Ideal.span {r}) M) (n : ℕ)
    (hx : ∀ (k : ℕ) (t : M), r ^ k • t = 0 →
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t ≠ eval (Ideal.span {r}) M n x) :
    f x ≠ 0 := by
  intro hfx
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers r) f).1 hfx
  rw [Submonoid.smul_def] at hk
  exact pow_smul_ne_zero_of_forall_mkQ_ne_eval x n hx k hk

end AdicCompletion
